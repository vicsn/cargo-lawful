"""cargo lawful coverage: the traces of the laws and the reports of the scripts in coverage/."""

from pathlib import Path
import subprocess
import sys

from .config import BUNDLE, CONFIG, packages
from .term import run
from .rustdoc import public_docs
from .lean import lean_name, project

def coverage(root, out, cfg, metadata, entries, args):
    """Trace the current extraction, independently of the handwritten proof build."""
    entries = [e for e in entries if e["laws"]]
    if not entries:
        raise ValueError("coverage needs an Aeneas extraction with laws")
    scripts = BUNDLE / "coverage"
    dest = out / "coverage"
    dest.mkdir(exist_ok=True)
    empty = out / "empty"
    empty.mkdir(exist_ok=True)
    lean = project(root, out, cfg, [dict(e, proofs=str(empty)) for e in entries])
    traces = {}
    models = {crate.replace("-", "_") for source in cfg["models"] for crate in source["crates"]}
    for entry in entries:
        for module in entry["laws"]:
            name = module["module"]
            ns = lean_name(name)
            driver = lean / "Coverage.lean"
            driver.write_text(f"import {entry['lib']}.Gen.Funs\nimport LawfulCheck.Coverage\n"
                              f"#law_coverage {ns}\n")
            data = run(lean, "lake", "lean", driver.name, capture=True)
            rows = [line.split("\t") for line in data.splitlines() if line.count("\t") == 6]
            found = sorted(row[0] for row in rows if row[1] == f"{ns}.{row[0]}")
            if found != module["laws"]:
                raise ValueError(f"coverage of {name} differs from the tracked laws: {found}")
            traces[name] = dest / f"{ns}.tsv"
            # Model paths are relative to the model crate. Keep them outside the
            # workspace even when the workspace also has a file named src/lib.rs.
            for row in rows:
                crate = row[2].split("::", 1)[0]
                if crate in models and not Path(row[3]).is_absolute():
                    row[3] = f"/models/{crate}/{row[3]}"
            traces[name].write_text("".join("\t".join(row) + "\n" for row in rows))

    failures = []

    def report(script, *options):
        result = subprocess.run([sys.executable, "-I", scripts / script, *options], cwd=root)
        if result.returncode:
            failures.append(Path(script).stem)

    pairs = [f"{name}={path}" for name, path in traces.items()]
    mode = ["--write"] if args.write else ["--check"] if args.check else []
    if not args.reverse:
        report("trusted.py", "--laws", *pairs, *mode)
        if "coverage" not in cfg and not args.public:
            if failures:
                raise ValueError("trusted coverage failed")
            return
    options = cfg.get("coverage", {})
    names = [e["cargo"] for e in entries]
    if not args.reverse:
        names.extend(options.get("packages", []))
        # The libraries of the workspace that the laws reach are documented too, so that a law
        # which calls into another crate needs no entry in coverage.packages.
        workspace = {p["crate"]: p["name"] for p in packages(root, metadata, None)}
        reached = {line.split("\t")[2].split("::", 1)[0] for path in traces.values()
                   for line in path.read_text().splitlines() if line.count("\t") == 6}
        names.extend(workspace[c] for c in sorted(reached) if c in workspace)
    libs = packages(root, metadata, sorted(set(names)))
    rustdoc = public_docs(root, dest / "cargo", libs)
    if not args.reverse:
        report("public.py", "--laws", *pairs, "--rustdoc", *rustdoc.values(),
               "--tsv", dest / "public.tsv", "--config", root / CONFIG, *mode,
               *(["--partial"] if args.package else []))
        if failures:
            raise ValueError(f"{', '.join(failures)} coverage failed")
        return
    for entry in entries:
        crate = entry["crate"]
        graph = dest / f"{crate}.json"
        # Dylint nests a Cargo target directory per toolchain. Invalidate only this
        # package so a cached cargo check cannot silently skip writing the graph.
        for target in (dest / "dylint/dylint/target").glob("*"):
            if target.is_dir():
                run(root, "cargo", "clean", "-p", entry["cargo"], "--target-dir", target)
        graph.unlink(missing_ok=True)
        run(root, "cargo", "dylint", "--path", scripts / "callgraph", "--",
            "-p", entry["cargo"], "--lib", LAW_CALLGRAPH_OUT=str(dest),
            CARGO_TARGET_DIR=str(dest / "dylint"))
        if not graph.is_file():
            raise ValueError(f"Dylint did not write {graph}")
        print(f"## {entry['package']}", flush=True)
        report("report.py", "--crate", crate, "--rustdoc", rustdoc[crate], "--graph", graph,
               "--laws", *(traces[m["module"]] for m in entry["laws"]),
               "--only", args.only, "--json", dest / f"report-{crate}.json")
    if failures:
        raise ValueError("reverse coverage failed")
