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

def pipeline(action, root, out, cfg, selected, metadata, artifacts, laws_module=LAWS_MODULE,
             parts=None, law=None, module=None):
    """Run action on the selected packages. The proofs of a package are the Lean library
    <artifacts>/<Lib>, which is not an input of the extraction."""
    inputs = dict(source=source_inputs(root, out, artifacts),
                  bundle=fingerprint(BUNDLE, files(BUNDLE)), models=model_inputs(root, cfg))
    chosen = packages(root, metadata, selected)
    manifest_path = out / "manifest.json"
    # extract tracks the laws again when the source changed since they were tracked.
    tracked = load(manifest_path) if action == "extract" else None
    if action in ("track-laws", "check") or (
            action == "extract" and (not tracked or tracked["inputs"] != inputs)):
        manifest_path.unlink(missing_ok=True)
        entries = {}
        documented = document(root, out, cfg, chosen,
                              laws_module=None if selected else laws_module)
        for package in documented:
            impls = discover(out, package)
            laws = law_modules(out, package, laws_module)
            if not impls and not laws:
                continue
            entry = dict(
                package=package["name"], cargo=package["name"], crate=package["crate"],
                manifest=package["manifest_path"], lib=camel(package["crate"]),
                impls=impls, contracts=contract_paths(out, package), laws=laws)
            entries.update((e["package"], e) for e in split_parts(cfg, entry))
        if not entries:
            raise ValueError("found no implementation of a Lawful trait and no law "
                             f"(functions returning bool in a module {laws_module})")
        assume_elsewhere(root, out, cfg, metadata, entries.values())
        manifest = dict(inputs=inputs, packages=entries)
        save(manifest_path, manifest)
    else:
        manifest = load(manifest_path)
        if not manifest:
            raise ValueError("run cargo lawful track-laws first")
        if manifest["inputs"] != inputs:
            raise ValueError("the source or cargo-lawful changed: rerun track-laws")
    names = [n for p in chosen for n, e in manifest["packages"].items() if e["cargo"] == p["name"]]
    if selected and len({manifest["packages"][n]["cargo"] for n in names}) != len(set(selected)):
        raise ValueError("a selected package has no tracked lawful implementation or law: "
                         "rerun track-laws")
    if parts:
        known = sorted({n.partition(".")[2] for n in names} - {""})
        if unknown := sorted(set(parts) - set(known)):
            raise ValueError(f"no part {', '.join(unknown)} among the tracked parts: {', '.join(known) or 'none'}")
        names = [n for n in names if n.partition(".")[2] in parts]
    if law:
        names = [n for n in names for m in manifest["packages"][n]["laws"]
                 if any(law in (c, f"{m['module']}::{c}") for c in m["laws"])]
        if not names:
            raise ValueError(f"no tracked law {law}")
    entries = [dict(manifest["packages"][n], proofs=str(artifacts / manifest["packages"][n]["lib"]))
               for n in dict.fromkeys(names)]
    by_name = {p["name"]: p for p in chosen}
    receipt_path, report_path = out / "extraction.json", out / "report.json"

    def proofs_of(entry):
        return Path(entry["proofs"])

    def state():
        return dict(inputs=inputs,
                    generated={e["package"]: fingerprint(out / "gen" / e["package"],
                                                         files(out / "gen" / e["package"]))
                               for e in entries})

    def proved():
        return dict(state(), proofs={e["package"]: fingerprint(proofs_of(e), files(proofs_of(e)))
                                     for e in entries})

    result = dict(packages=entries)
    if action in ("status", "coverage", "audit"):
        receipt, report = load(receipt_path) or {}, load(report_path) or {}
        current = state()
        result["extracted"] = all(receipt.get("inputs") == inputs
                                  and receipt.get("generated", {}).get(e["package"])
                                  == current["generated"][e["package"]] for e in entries)
        if action == "coverage":
            return result
        now = proved()
        result["proved"] = result["extracted"] and all(
            report.get("proofs", {}).get(e["package"]) == now["proofs"][e["package"]]
            and report.get("generated", {}).get(e["package"]) == now["generated"][e["package"]]
            for e in entries)
        return result
    if action == "track-laws":
        return result
    if action in ("extract", "check"):
        report_path.unlink(missing_ok=True)
        receipt = load(receipt_path) or {}
        if receipt.get("inputs") != inputs:
            receipt = dict(inputs=inputs, generated={})
        failed = {}
        for entry in entries:
            try:
                receipt["generated"].pop(entry["package"], None)
                save(receipt_path, receipt)
                receipt["generated"][entry["package"]] = derive_and_extract(
                    root, out, cfg, by_name[entry["cargo"]], entry)
                save(receipt_path, receipt)
                fresh, trial = not proofs_of(entry).exists(), None
                if entry.get("contracts"):
                    trial = scaffold_contracts(root, out, cfg, entry)
                if fresh:
                    scaffold(root, out, cfg, entry, trial)
            except (ValueError, subprocess.CalledProcessError) as error:
                # The other packages and parts are still extracted and proved.
                if len(entries) == 1:
                    raise
                failed[entry["package"]] = str(error)
                status("Failed", f"the extraction of {entry['package']}: {error}", "1;31")
        if failed:
            result["failed"] = failed
            entries[:] = [e for e in entries if e["package"] not in failed]
            if action == "extract" or not entries:
                raise ValueError(f"the extraction of {', '.join(failed)} failed")
        result["extracted"] = not failed
    if action in ("prove", "check"):
        receipt, current = load(receipt_path) or {}, state()
        if receipt.get("inputs") != inputs or any(
                receipt.get("generated", {}).get(e["package"]) != current["generated"][e["package"]]
                for e in entries):
            raise ValueError("missing or stale extraction: rerun extract")
        before = proved()
        prove(root, out, cfg, entries, law, module)
        if module:
            return result
        report = load(report_path) or {}
        if report.get("inputs") != inputs:
            report = dict(inputs=inputs, generated={}, proofs={})
        report["generated"].update(before["generated"])
        report["proofs"].update(before["proofs"])
        save(report_path, report)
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
