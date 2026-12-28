"""cargo lawful audit: the inputs of the report of audit/report.py."""

from pathlib import Path
import subprocess
import sys
import tomllib

from .config import BUNDLE, CONFIG, package_cfg, packages, VERSION
from .term import run
from .store import save
from .rustdoc import public_docs
from .models import describe_models, models_root
from .lean import lean_name, project

def audit(root, out, cfg, metadata, result, args):
    """Export a trusted-code audit report for the selected packages from the current extraction."""
    entries = [e for e in result["packages"] if e["laws"] or e["impls"]]
    if not entries:
        raise ValueError("audit needs an Aeneas extraction with laws or lawful implementations")
    dest = out / "audit"
    dest.mkdir(exist_ok=True)
    empty = out / "empty"
    empty.mkdir(exist_ok=True)
    lean = project(root, out, cfg, [dict(e, proofs=str(empty)) for e in entries])
    models = {crate.replace("-", "_") for source in cfg["models"] for crate in source["crates"]}
    lock = tomllib.loads((root / "Cargo.lock").read_text()) if (root / "Cargo.lock").is_file() else {}
    locked_all = {}
    for p in lock.get("package", []):
        locked_all.setdefault(p["name"], []).append(p["version"])

    def rewrite_model_rows(data, filter_law=None):
        kept = []
        for line in data.splitlines():
            fields = line.split("\t")
            if not fields or fields[0] not in ("fn", "assumed_trait", "external", "opaque_type", "opaque_fn"):
                continue
            if filter_law and fields[1] != filter_law:
                continue
            if fields[0] == "fn" and len(fields) == 8:
                crate = fields[3].split("::", 1)[0]
                if crate in models and not Path(fields[4]).is_absolute():
                    fields[4] = f"/models/{crate}/{fields[4]}"
            kept.append("\t".join(fields) + "\n")
        return "".join(kept)

    by_cargo = {}
    reached_crates = set()
    for entry in entries:
        traces = []
        for module in entry.get("laws", []):
            name = module["module"]
            ns = lean_name(name)
            driver = lean / "Audit.lean"
            driver.write_text(f"import {entry['lib']}.Gen.Funs\nimport LawfulCheck.Audit\n"
                              f"#law_audit {ns}\n")
            data = run(lean, "lake", "lean", driver.name, capture=True)
            law_filter = None
            if args.law:
                law_filter = args.law.rsplit("::", 1)[-1]
                if law_filter not in module["laws"]:
                    continue
            tsv_path = dest / f"{entry['package']}.{ns}.tsv"
            rewritten = rewrite_model_rows(data, law_filter)
            tsv_path.write_text(rewritten)
            for row in rewritten.splitlines():
                parts = row.split("\t")
                if parts[0] == "fn" and len(parts) == 8:
                    reached_crates.add(parts[3].split("::", 1)[0])
            traces.append(dict(kind="law", module=name, path=str(tsv_path)))
        if entry.get("impls") and not args.law:
            driver = lean / "Audit.lean"
            driver.write_text(f"import {entry['lib']}.Gen.Funs\nimport LawfulCheck.Audit\n"
                              f"#lawful_impl_audit {entry['crate']}\n")
            data = run(lean, "lake", "lean", driver.name, capture=True)
            tsv_path = dest / f"{entry['package']}.impls.tsv"
            tsv_path.write_text(rewrite_model_rows(data))
            traces.append(dict(kind="trait_law", module=entry["crate"], path=str(tsv_path)))

        pcfg = package_cfg(cfg, entry["package"])
        llbc_path = out / "llbc" / f"{entry['package']}.llbc"
        if not llbc_path.is_file():
            llbc_path = out / f"{entry['crate']}.llbc"
        drops_path = out / "drops" / f"{entry['package']}.json"
        part = entry["package"].partition(".")[2] or None
        pkg_bucket = by_cargo.setdefault(entry["cargo"], dict(
            package=entry["cargo"], crate=entry["crate"], entries=[]))
        pkg_bucket["entries"].append(dict(
            entry=entry["package"],
            part=part,
            lib=entry["lib"],
            charon=pcfg["charon"],
            aeneas=pcfg["aeneas"],
            silence_tracing=pcfg["silence"],
            llbc=str(llbc_path) if llbc_path.is_file() else None,
            drops=str(drops_path) if drops_path.is_file() else None,
            traces=traces,
        ))

    # Build rustdoc JSON for Link to production when laws are present.
    rustdoc_paths = []
    if any(e.get("laws") for e in entries):
        names = [e["cargo"] for e in entries]
        names.extend(cfg.get("coverage", {}).get("packages", []))
        workspace = {p["crate"]: p["name"] for p in packages(root, metadata, None)}
        names.extend(workspace[c] for c in sorted(reached_crates) if c in workspace)
        libs = packages(root, metadata, sorted(set(names)))
        rustdoc_paths = [str(path) for path in public_docs(root, dest / "cargo", libs).values()]

    git_rev = None
    try:
        git_rev = run(root, "git", "rev-parse", "HEAD", capture=True).strip()
    except (OSError, ValueError, subprocess.CalledProcessError):
        pass

    models_meta = []
    for source in cfg["models"]:
        versions = {}
        base = models_root(root, source)
        for crate in source["crates"]:
            req = None
            manifest_file = base / crate / "Cargo.toml"
            if manifest_file.is_file():
                req = tomllib.loads(manifest_file.read_text()).get("package", {}).get(
                    "metadata", {}).get("model", {}).get("versions")
            versions[crate] = dict(locked=locked_all.get(crate, []), requirement=req)
        models_meta.append(dict(source=describe_models(source), crates=list(source["crates"]),
                                versions=versions))

    manifest_data = dict(
        workspace_root=str(root),
        git_rev=git_rev,
        cargo_lawful_version=VERSION,
        release=cfg["release"],
        proved=bool(result.get("proved")),
        lean_models=cfg.get("lean-models"),
        lint_diff_baseline=cfg.get("lint", {}).get("diff", {}).get("baseline"),
        models=models_meta,
        config_path=str(root / CONFIG) if (root / CONFIG).is_file() else None,
        derived_path=str(out / "derived.json") if (out / "derived.json").is_file() else None,
        rustdoc=rustdoc_paths,
        packages=list(by_cargo.values()),
    )
    input_path = dest / "input.json"
    save(input_path, manifest_data)
    fmt = "json" if args.json else args.format
    cmd = [sys.executable, "-I", BUNDLE / "audit/report.py", "--input", str(input_path), "--format", fmt]
    if args.output:
        cmd += ["--output", str(args.output)]
    res = subprocess.run(cmd, cwd=root)
    if res.returncode:
        raise ValueError("audit report failed")
