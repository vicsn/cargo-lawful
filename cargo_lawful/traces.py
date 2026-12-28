"""cargo lawful coverage: the traces of the laws and the reports of the scripts in coverage/."""

from pathlib import Path
import subprocess
import sys

from .config import BUNDLE, CONFIG, packages
from .term import run
from .rustdoc import public_docs, reached_libs
from .lean import extraction_project, lean_name, lean_report, model_file

SCRIPTS = BUNDLE / "coverage"


def law_traces(lean, dest, entries, models):
    """Trace what each law of entries reaches, into one TSV file per module of laws. Returns the
    files by module."""
    traces = {}
    for entry in entries:
        for module in entry["laws"]:
            name = module["module"]
            ns = lean_name(name)
            data = lean_report(lean, entry["lib"], "Coverage", f"#law_coverage {ns}")
            rows = [line.split("\t") for line in data.splitlines() if line.count("\t") == 6]
            found = sorted(row[0] for row in rows if row[1] == f"{ns}.{row[0]}")
            if found != module["laws"]:
                raise ValueError(f"coverage of {name} differs from the tracked laws: {found}")
            for row in rows:
                row[3] = model_file(models, row[2], row[3])
            traces[name] = dest / f"{ns}.tsv"
            traces[name].write_text("".join("\t".join(row) + "\n" for row in rows))
    return traces


def script(root, name, *options):
    """Run a script of coverage/ on the workspace. Whether it succeeded."""
    return not subprocess.run([sys.executable, "-I", SCRIPTS / name, *options], cwd=root).returncode


def reverse(root, dest, entries, traces, rustdoc, only):
    """Report, for each package, the public functions that no law reaches, from the call graph
    that Dylint writes."""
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
        run(root, "cargo", "dylint", "--path", SCRIPTS / "callgraph", "--",
            "-p", entry["cargo"], "--lib", LAW_CALLGRAPH_OUT=str(dest),
            CARGO_TARGET_DIR=str(dest / "dylint"))
        if not graph.is_file():
            raise ValueError(f"Dylint did not write {graph}")
        print(f"## {entry['package']}", flush=True)
        failed |= not script(root, "report.py", "--crate", crate, "--rustdoc", rustdoc[crate],
                             "--graph", graph, "--laws", *(traces[m["module"]] for m in entry["laws"]),
                             "--only", only, "--json", dest / f"report-{crate}.json")
    if failed:
        raise ValueError("reverse coverage failed")


def coverage(root, out, cfg, metadata, entries, args):
    """Trace the current extraction, independently of the handwritten proof build, and report how
    much of what each law runs is lawful code (trusted.py) and how each law is linked to
    production (public.py), or with --reverse what no law reaches (report.py)."""
    entries = [e for e in entries if e["laws"]]
    if not entries:
        raise ValueError("coverage needs an Aeneas extraction with laws")
    dest = out / "coverage"
    dest.mkdir(exist_ok=True)
    lean = extraction_project(root, out, cfg, entries)
    models = {crate.replace("-", "_") for source in cfg["models"] for crate in source["crates"]}
    traces = law_traces(lean, dest, entries, models)
    pairs = [f"{name}={path}" for name, path in traces.items()]
    mode = ["--write"] if args.write else ["--check"] if args.check else []
    failures = []
    if not args.reverse:
        if not script(root, "trusted.py", "--laws", *pairs, *mode):
            failures.append("trusted")
        if "coverage" not in cfg and not args.public:
            if failures:
                raise ValueError("trusted coverage failed")
            return
    if args.reverse:
        libs = packages(root, metadata, sorted({e["cargo"] for e in entries}))
    else:
        reached = {line.split("\t")[2].split("::", 1)[0] for path in traces.values()
                   for line in path.read_text().splitlines() if line.count("\t") == 6}
        libs = reached_libs(root, metadata, cfg, entries, reached)
    rustdoc = public_docs(root, dest / "cargo", libs)
    if args.reverse:
        reverse(root, dest, entries, traces, rustdoc, args.only)
        return
    if not script(root, "public.py", "--laws", *pairs, "--rustdoc", *rustdoc.values(),
                  "--tsv", dest / "public.tsv", "--config", root / CONFIG, *mode,
                  *(["--partial"] if args.package else [])):
        failures.append("public")
    if failures:
        raise ValueError(f"{', '.join(failures)} coverage failed")
