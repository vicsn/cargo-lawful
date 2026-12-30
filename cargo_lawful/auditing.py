"""cargo lawful audit: the inputs of the report of audit/report.py, and of that of
audit/reverse.py."""

import subprocess
import sys
import tomllib

from .config import BUNDLE, CONFIG, package_cfg, packages, VERSION
from .term import run
from .store import save
from .rustdoc import public_docs, reached_libs
from .models import describe_models, locked_versions, models_root
from .lean import extraction_project, lean_name, lean_report, model_file

# The kinds of rows that the checker prints for an audit.
ROWS = ("fn", "type", "assumed_trait", "external", "opaque_type", "opaque_fn")


def audit_rows(data, models, law=None):
    """The rows of what the checker prints, as text: all of them, or those of one law. The files
    of models are named as the reports name them."""
    kept = []
    for line in data.splitlines():
        fields = line.split("\t")
        if not fields or fields[0] not in ROWS or (law and fields[1] != law):
            continue
        if fields[0] in ("fn", "type") and len(fields) == 8:
            fields[4] = model_file(models, fields[3], fields[4])
        kept.append("\t".join(fields) + "\n")
    return "".join(kept)


def entry_traces(lean, dest, entry, models, law):
    """Trace what the laws of an entry depend on, one TSV file per module of laws, and what the
    trait laws of its implementations do, unless one law is asked for. Returns the files, and the
    crates that the laws reach."""
    traces, reached = [], set()
    only = law.rsplit("::", 1)[-1] if law else None
    for module in entry.get("laws", []):
        name = module["module"]
        ns = lean_name(name)
        data = lean_report(lean, entry["lib"], "Audit", f"#law_audit {ns}")
        if only and only not in module["laws"]:
            continue
        rows = audit_rows(data, models, only)
        path = dest / f"{entry['package']}.{ns}.tsv"
        path.write_text(rows)
        for row in rows.splitlines():
            fields = row.split("\t")
            if fields[0] in ("fn", "type") and len(fields) == 8:
                reached.add(fields[3].split("::", 1)[0])
        traces.append(dict(kind="law", module=name, path=str(path)))
    if entry.get("impls") and not law:
        data = lean_report(lean, entry["lib"], "Audit", f"#lawful_impl_audit {entry['crate']}")
        path = dest / f"{entry['package']}.impls.tsv"
        path.write_text(audit_rows(data, models))
        traces.append(dict(kind="trait_law", module=entry["crate"], path=str(path)))
    return traces, reached


def entry_record(out, cfg, entry, traces):
    """What the report reads of one entry: its options, its translation, its verified drops and
    its traces."""
    options = package_cfg(cfg, entry["package"])
    llbc = out / "llbc" / f"{entry['package']}.llbc"
    if not llbc.is_file():
        llbc = out / f"{entry['crate']}.llbc"
    drops = out / "drops" / f"{entry['package']}.json"
    return dict(
        entry=entry["package"], part=entry["package"].partition(".")[2] or None, lib=entry["lib"],
        charon=options["charon"], aeneas=options["aeneas"], silence_tracing=options["silence"],
        llbc=str(llbc) if llbc.is_file() else None, drops=str(drops) if drops.is_file() else None,
        traces=traces)


def model_sources(root, cfg):
    """The model directories of lawful.toml, each with the versions of its crates: those that
    Cargo.lock locks, and those that the model says it covers."""
    locked = locked_versions(root) if (root / "Cargo.lock").is_file() else {}
    sources = []
    for source in cfg["models"]:
        versions, base = {}, models_root(root, source)
        for crate in source["crates"]:
            manifest = base / crate / "Cargo.toml"
            covered = None
            if manifest.is_file():
                covered = tomllib.loads(manifest.read_text()).get("package", {}).get(
                    "metadata", {}).get("model", {}).get("versions")
            versions[crate] = dict(locked=locked.get(crate, []), requirement=covered)
        sources.append(dict(source=describe_models(source), crates=list(source["crates"]),
                            versions=versions))
    return sources


def workspace_crates(metadata):
    """The crates of the workspace, by the names that Rust paths give them: what an assumption
    about target code is about."""
    members = set(metadata["workspace_members"])
    return sorted({target["name"].replace("-", "_") for package in metadata["packages"]
                   if package["id"] in members for target in package["targets"]
                   if {"lib", "rlib", "proc-macro"} & set(target["kind"])})


def revision(root):
    """The commit of the workspace, if Git knows one."""
    try:
        return run(root, "git", "rev-parse", "HEAD", capture=True).strip()
    except (OSError, ValueError, subprocess.CalledProcessError):
        return None


def reverse(root, dest, metadata, entries, traces, only):
    """Report, for each package, the public functions that reach what its laws cover, from the
    call graph that Dylint writes. traces holds the files of the traces of each entry."""
    libs = packages(root, metadata, sorted({e["cargo"] for e in entries}))
    rustdoc = public_docs(root, dest / "cargo", libs)
    failed = False
    for entry in entries:
        crate = entry["crate"]
        graph = dest / f"{crate}.json"
        # Dylint nests a Cargo target directory per toolchain. Invalidate only this
        # package so a cached cargo check cannot silently skip writing the graph.
        for target in (dest / "dylint/dylint/target").glob("*"):
            if target.is_dir():
                run(root, "cargo", "clean", "-p", entry["cargo"], "--target-dir", target)
        graph.unlink(missing_ok=True)
        run(root, "cargo", "dylint", "--path", BUNDLE / "audit/callgraph", "--",
            "-p", entry["cargo"], "--lib", LAW_CALLGRAPH_OUT=str(dest),
            CARGO_TARGET_DIR=str(dest / "dylint"))
        if not graph.is_file():
            raise ValueError(f"Dylint did not write {graph}")
        print(f"## {entry['package']}", flush=True)
        command = [sys.executable, "-I", BUNDLE / "audit/reverse.py", "--crate", crate,
                   "--rustdoc", rustdoc[crate], "--graph", graph, "--laws", *traces[entry["package"]],
                   "--only", only, "--json", dest / f"reverse-{crate}.json"]
        failed |= bool(subprocess.run(command, cwd=root).returncode)
    if failed:
        raise ValueError("the reverse report failed")


def audit(root, out, cfg, metadata, result, args):
    """Export a trusted-code audit report for the selected packages from the current extraction,
    or with --reverse the report of the public functions that reach what the laws cover."""
    entries = [e for e in result["packages"] if e["laws"] or (e["impls"] and not args.reverse)]
    if not entries:
        raise ValueError("audit needs an Aeneas extraction with laws or lawful implementations")
    dest = out / "audit"
    dest.mkdir(exist_ok=True)
    lean = extraction_project(root, out, cfg, entries)
    models = {crate.replace("-", "_") for source in cfg["models"] for crate in source["crates"]}
    by_cargo, reached, of_laws = {}, set(), {}
    for entry in entries:
        traces, crates = entry_traces(lean, dest, entry, models, args.law)
        reached |= crates
        of_laws[entry["package"]] = [t["path"] for t in traces if t["kind"] == "law"]
        by_cargo.setdefault(entry["cargo"], dict(
            package=entry["cargo"], crate=entry["crate"], entries=[],
        ))["entries"].append(entry_record(out, cfg, entry, traces))
    if args.reverse:
        reverse(root, dest, metadata, entries, of_laws, args.only)
        return
    # The public documentation says how each law is linked to production.
    rustdoc = []
    if any(e.get("laws") for e in entries):
        libs = reached_libs(root, metadata, cfg, entries, reached)
        rustdoc = [str(path) for path in public_docs(root, dest / "cargo", libs).values()]
    inputs = dest / "input.json"
    save(inputs, dict(
        workspace_root=str(root),
        workspace_crates=workspace_crates(metadata),
        git_rev=revision(root),
        cargo_lawful_version=VERSION,
        release=cfg["release"],
        proved=bool(result.get("proved")),
        lean_models=cfg.get("lean-models"),
        lint_diff_baseline=cfg.get("lint", {}).get("diff", {}).get("baseline"),
        models=model_sources(root, cfg),
        config_path=str(root / CONFIG) if (root / CONFIG).is_file() else None,
        derived_path=str(out / "derived.json") if (out / "derived.json").is_file() else None,
        rustdoc=rustdoc,
        packages=list(by_cargo.values()),
    ))
    command = [sys.executable, "-I", BUNDLE / "audit/report.py", "--input", str(inputs),
               "--format", "json" if args.json else args.format]
    if args.format == "pdf" and not args.output:
        raise ValueError("--format pdf needs --output: a PDF is not written to the terminal")
    if args.output:
        command += ["--output", str(args.output)]
    # A report of one law knows the links of that law alone.
    if not args.law:
        command += ["--links", str(dest / "links.tsv")]
    if subprocess.run(command, cwd=root).returncode:
        raise ValueError("audit report failed")
