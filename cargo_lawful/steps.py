"""The steps track-laws, extract, prove, check and status over the selected packages."""

from pathlib import Path
import subprocess
import tomllib

from .config import BUNDLE, camel, CONFIG, LAWS_MODULE, packages, split_parts
from .term import status
from .store import files, fingerprint, load, save, source_inputs
from .rustdoc import assume_elsewhere, contract_paths, discover, document, law_modules
from .models import model_inputs
from .proofs import prove, scaffold, scaffold_contracts
from .derive import derive_and_extract

class Pipeline:
    """The steps over the selected packages of one workspace, and what the output directory records
    of them: manifest.json (the laws tracked), extraction.json (the receipt of each extraction)
    and report.json (what was proved). Each record names the inputs it is of."""

    def __init__(self, root, out, cfg, selected, metadata, artifacts, laws_module):
        self.root, self.out, self.cfg, self.selected = root, out, cfg, selected
        self.metadata, self.artifacts, self.laws_module = metadata, artifacts, laws_module
        self.inputs = dict(source=source_inputs(root, out, artifacts),
                           bundle=fingerprint(BUNDLE, files(BUNDLE)), models=model_inputs(root, cfg))
        self.chosen = packages(root, metadata, selected)
        self.manifest_path = out / "manifest.json"
        self.receipt_path, self.report_path = out / "extraction.json", out / "report.json"
        self.entries = []

    def track(self):
        """Document the packages and record their lawful implementations, contracts and laws."""
        self.manifest_path.unlink(missing_ok=True)
        entries = {}
        documented = document(self.root, self.out, self.cfg, self.chosen,
                              laws_module=None if self.selected else self.laws_module)
        for package in documented:
            impls = discover(self.out, package)
            laws = law_modules(self.out, package, self.laws_module)
            if not impls and not laws:
                continue
            entry = dict(
                package=package["name"], cargo=package["name"], crate=package["crate"],
                manifest=package["manifest_path"], lib=camel(package["crate"]),
                impls=impls, contracts=contract_paths(self.out, package), laws=laws)
            entries.update((e["package"], e) for e in split_parts(self.cfg, entry))
        if not entries:
            raise ValueError("found no implementation of a Lawful trait and no law "
                             f"(functions returning bool in a module {self.laws_module})")
        assume_elsewhere(self.root, self.out, self.cfg, self.metadata, entries.values())
        manifest = dict(inputs=self.inputs, packages=entries)
        save(self.manifest_path, manifest)
        return manifest

    def tracked(self):
        """The record of the laws, which must be of these inputs."""
        manifest = load(self.manifest_path)
        if not manifest:
            raise ValueError("run cargo lawful track-laws first")
        if manifest["inputs"] != self.inputs:
            raise ValueError("the source or cargo-lawful changed: rerun track-laws")
        return manifest

    def select(self, manifest, parts, law):
        """Keep the entries of the chosen packages, of parts and of the part that holds law, each
        with the directory of its proofs: the Lean library <artifacts>/<Lib>, which is not an
        input of the extraction."""
        tracked = manifest["packages"]
        names = [n for p in self.chosen for n, e in tracked.items() if e["cargo"] == p["name"]]
        if self.selected and len({tracked[n]["cargo"] for n in names}) != len(set(self.selected)):
            raise ValueError("a selected package has no tracked lawful implementation or law: "
                             "rerun track-laws")
        if parts:
            known = sorted({n.partition(".")[2] for n in names} - {""})
            if unknown := sorted(set(parts) - set(known)):
                raise ValueError(f"no part {', '.join(unknown)} among the tracked parts: "
                                 f"{', '.join(known) or 'none'}")
            names = [n for n in names if n.partition(".")[2] in parts]
        if law:
            names = [n for n in names for m in tracked[n]["laws"]
                     if any(law in (c, f"{m['module']}::{c}") for c in m["laws"])]
            if not names:
                raise ValueError(f"no tracked law {law}")
        self.entries = [dict(tracked[n], proofs=str(self.artifacts / tracked[n]["lib"]))
                        for n in dict.fromkeys(names)]

    def generated(self):
        """The digest of the extraction of each entry."""
        return {e["package"]: fingerprint(self.out / "gen" / e["package"],
                                          files(self.out / "gen" / e["package"]))
                for e in self.entries}

    def proofs(self):
        """The digest of the proofs of each entry."""
        return {e["package"]: fingerprint(Path(e["proofs"]), files(Path(e["proofs"])))
                for e in self.entries}

    def extracted(self):
        """Whether the receipt is of these inputs and of the extraction on disk."""
        receipt, generated = load(self.receipt_path) or {}, self.generated()
        return receipt.get("inputs") == self.inputs and all(
            receipt.get("generated", {}).get(name) == digest for name, digest in generated.items())

    def proved(self):
        """Whether what was proved is the extraction and the proofs on disk."""
        report, generated, proofs = load(self.report_path) or {}, self.generated(), self.proofs()
        return all(report.get("proofs", {}).get(e["package"]) == proofs[e["package"]]
                   and report.get("generated", {}).get(e["package"]) == generated[e["package"]]
                   for e in self.entries)

    def extract(self):
        """Extract each entry, and scaffold the proofs of one that has none. Returns the entries
        that failed, with why: the others are still extracted, and stay to be proved."""
        self.report_path.unlink(missing_ok=True)
        receipt = load(self.receipt_path) or {}
        if receipt.get("inputs") != self.inputs:
            receipt = dict(inputs=self.inputs, generated={})
        by_name = {p["name"]: p for p in self.chosen}
        failed = {}
        for entry in self.entries:
            try:
                receipt["generated"].pop(entry["package"], None)
                save(self.receipt_path, receipt)
                receipt["generated"][entry["package"]] = derive_and_extract(
                    self.root, self.out, self.cfg, by_name[entry["cargo"]], entry)
                save(self.receipt_path, receipt)
                fresh, trial = not Path(entry["proofs"]).exists(), None
                if entry.get("contracts"):
                    trial = scaffold_contracts(self.root, self.out, self.cfg, entry)
                if fresh:
                    scaffold(self.root, self.out, self.cfg, entry, trial)
            except (ValueError, subprocess.CalledProcessError) as error:
                if len(self.entries) == 1:
                    raise
                failed[entry["package"]] = str(error)
                status("Failed", f"the extraction of {entry['package']}: {error}", "1;31")
        self.entries[:] = [e for e in self.entries if e["package"] not in failed]
        return failed

    def prove(self, law, module):
        """Build the proofs against the extraction, which must be current, and record what is
        proved. With module, only that module is built, and nothing is recorded."""
        if not self.extracted():
            raise ValueError("missing or stale extraction: rerun extract")
        generated, proofs = self.generated(), self.proofs()
        prove(self.root, self.out, self.cfg, self.entries, law, module)
        if module:
            return
        report = load(self.report_path) or {}
        if report.get("inputs") != self.inputs:
            report = dict(inputs=self.inputs, generated={}, proofs={})
        report["generated"].update(generated)
        report["proofs"].update(proofs)
        save(self.report_path, report)


def pipeline(action, root, out, cfg, selected, metadata, artifacts, laws_module=LAWS_MODULE,
             parts=None, law=None, module=None):
    """Run action on the selected packages: a step (track-laws, extract, prove, check, status), or
    the selection of a report over a current extraction (audit, or extracted, which asks only
    whether the extraction is current). Returns the entries of
    the packages, with whether they are extracted and proved where the action tells."""
    steps = Pipeline(root, out, cfg, selected, metadata, artifacts, laws_module)
    # extract tracks the laws again when the source changed since they were tracked.
    stale = action == "extract" and (load(steps.manifest_path) or {}).get("inputs") != steps.inputs
    manifest = steps.track() if action in ("track-laws", "check") or stale else steps.tracked()
    steps.select(manifest, parts, law)
    result = dict(packages=steps.entries)
    if action in ("status", "extracted", "audit"):
        result["extracted"] = steps.extracted()
        if action != "extracted":
            result["proved"] = result["extracted"] and steps.proved()
        return result
    if action in ("extract", "check"):
        failed = steps.extract()
        if failed:
            result["failed"] = failed
            if action == "extract" or not steps.entries:
                raise ValueError(f"the extraction of {', '.join(failed)} failed")
        result["extracted"] = not failed
    if action in ("prove", "check"):
        steps.prove(law, module)
        if module:
            return result
        result["proved"] = True
        if result.get("failed"):
            raise ValueError(f"the extraction of {', '.join(result['failed'])} failed; the rest is proved")
    return result


def own(out):
    """Create the output directory, or check that it is ours. Returns its marker, which is also the
    lock of what writes there."""
    out.mkdir(parents=True, exist_ok=True)
    marker = out / ".cargo-lawful"
    if not marker.exists() and any(out.iterdir()):
        raise ValueError("the output directory must be empty or owned by cargo-lawful")
    marker.touch()
    return marker


def proofs_dir(root, given):
    """The directory of the proofs: --artifacts, or else the key artifacts of lawful.toml, relative
    to the workspace root. One of them is required, so that the proofs never land somewhere that
    is cleaned with the build."""
    if given:
        return given.resolve()
    path = root / CONFIG
    named = tomllib.loads(path.read_text()).get("artifacts") if path.is_file() else None
    if not isinstance(named, str) or not named:
        raise ValueError(f"name the directory of the proofs: pass --artifacts, or set artifacts in "
                         f"{CONFIG}")
    return (root / named).resolve()
