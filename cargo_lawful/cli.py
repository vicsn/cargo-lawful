"""The command line of cargo lawful."""

import argparse
import fcntl
import json
from pathlib import Path
import re
import subprocess
import sys

from .config import BUNDLE, CONFIG, config, LAWS_MODULE, LINTERS, VERSION, workspace_flags
from .term import run, session, status
from .store import restamp, source_inputs
from .models import resolve, with_models
from .steps import own, pipeline, proofs_dir
from .initialize import init
from .traces import coverage
from .auditing import audit
from .changes import impact, probe
from .linters import lint

def main():
    parser = argparse.ArgumentParser(prog="cargo lawful", description=__doc__)
    parser.add_argument("--version", action="version", version=f"cargo lawful {VERSION}")
    parser.add_argument("action", choices=["init", "track-laws", "status", "extract", "prove",
                                           "check", "coverage", "audit", "lint", "impact", "probe"])
    parser.add_argument("linters", nargs="*", metavar="ARG",
                        help=f"with lint: the linters to run, of {', '.join(LINTERS)}; default: all "
                        "that lawful.toml configures. With impact: BASE or BASE..HEAD, the revisions "
                        "to compare; default: the baseline of [lint.diff] and the working tree. With "
                        "probe: <file>:<line> of a function, or a Charon pattern of one with -p")
    parser.add_argument("-p", "--package", action="append",
                        help="a workspace package (repeatable); default: the whole workspace")
    parser.add_argument("--part", action="append", metavar="NAME",
                        help="only the part NAME of [package.<name>.part.NAME] (repeatable)")
    parser.add_argument("--law", metavar="NAME",
                        help="only the package or part that holds the law NAME (or its full path), "
                        "and only its verdict")
    parser.add_argument("--module", metavar="NAME",
                        help="with prove: build only the module <Lib>.NAME of the proofs, such as "
                        "Holds, which is quick and checks no law")
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--artifacts", type=Path,
                        help="the directory of the proofs: those of a package are the Lean library "
                        "<dir>/<Lib>, written there when it has none; default: artifacts of "
                        "lawful.toml, relative to the workspace root")
    parser.add_argument("--laws-module", default=LAWS_MODULE,
                        help="the module whose functions returning bool are laws, by the end of "
                        f"its path (default: {LAWS_MODULE})")
    parser.add_argument("--models", type=Path, metavar="DIR", action="append",
                        help="a directory of models of dependencies in safe Rust, one crate per "
                        "model (or in its subdirectory models/); repeatable, no two may model the "
                        "same crate; default: [[models]] of lawful.toml")
    parser.add_argument("-v", "--verbose", action="store_true",
                        help="show the output of Cargo, Charon, Aeneas and Lake")
    parser.add_argument("--json", action="store_true", help="print the result as JSON on stdout")
    group = parser.add_argument_group("coverage")
    mode = group.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="reject stale law documentation")
    mode.add_argument("--write", action="store_true", help="refresh generated law documentation")
    mode.add_argument("--reverse", action="store_true", help="trace public callers with Dylint")
    group.add_argument("--only", default="", help="source path prefix for --reverse")
    group.add_argument("--public", action="store_true", help="require public entrypoints")
    group = parser.add_argument_group("audit")
    group.add_argument("--format", choices=["md", "json"], default="md",
                       help="audit report format: md (default) or json")
    group.add_argument("-o", "--output", type=Path,
                       help="write the audit report to PATH instead of stdout")
    group = parser.add_argument_group("lint")
    group.add_argument("--report", action="store_true",
                       help="print every difference from the baseline, exempt or not, and succeed")
    group.add_argument("--pr", metavar="REV",
                       help="with lint diff: production must be that of the baseline after the changes "
                       "of the commit REV, or of the range A..B, as when a pull request is applied to "
                       "a branch that holds lawful modules")
    args = parser.parse_args(sys.argv[2:] if sys.argv[1:2] == ["lawful"] else None)
    if args.action != "coverage" and (args.check or args.write or args.reverse or args.only or args.public):
        parser.error("coverage options require the coverage command")
    if args.action not in ("lint", "impact", "probe") and args.linters:
        parser.error("only lint, impact and probe take arguments")
    if args.action != "lint" and (args.report or args.pr):
        parser.error("--report and --pr require the lint command")
    if args.action == "lint" and (unknown := set(args.linters) - set(LINTERS)):
        parser.error(f"no linter {', '.join(sorted(unknown))}: choose from {', '.join(LINTERS)}")
    if args.action == "impact" and len(args.linters) > 1:
        parser.error("impact takes one argument: BASE or BASE..HEAD")
    if args.action == "probe" and len(args.linters) != 1:
        parser.error("probe takes one argument: <file>:<line>, or a pattern with -p")
    if args.module and args.action != "prove":
        parser.error("--module requires the prove command")
    if (args.part or args.law) and args.action in ("init", "track-laws", "lint", "impact"):
        parser.error(f"--part and --law do not apply to {args.action}")
    if args.part and args.action == "audit":
        parser.error("--part does not apply to audit")
    if args.action != "audit" and (args.output is not None or args.format != "md"):
        parser.error("--format and --output require the audit command")
    if args.only and not args.reverse:
        parser.error("--only requires --reverse")
    if args.action == "coverage" and (args.json or (args.reverse and args.public)):
        parser.error("coverage writes reports to disk and --reverse is separate from --public")
    session.verbose = args.verbose
    metadata = json.loads(run(Path.cwd(), "cargo", "metadata", "--locked", "--no-deps",
                              "--format-version", "1", capture=True))
    root = Path(metadata["workspace_root"])
    workspace_flags(root)
    cfg = (config(root, args.action == "impact") if args.action in ("lint", "impact") else
           resolve(root, metadata, with_models(config(root, args.action == "probe"), args.models))
           if args.action != "init" else None)
    out = (args.output_dir or Path(metadata["target_directory"]) / "lawful").resolve()
    if root.is_relative_to(out) or BUNDLE.is_relative_to(out):
        raise ValueError("choose a dedicated output directory")
    if args.action == "lint":
        own(out)
        lint(root, out, cfg, args.linters, args.report, args.pr)
        return
    if args.action == "impact":
        revisions = args.linters[0] if args.linters else cfg.get("lint", {}).get("diff", {}).get("baseline")
        if not revisions:
            raise ValueError(f"impact needs BASE or BASE..HEAD, or a baseline of [lint.diff] in {CONFIG}")
        with own(out).open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            # The traces are of this source if the extraction they were taken from is current.
            current = False
            try:
                full = resolve(root, metadata, with_models(config(root), args.models))
                current = pipeline("coverage", root, out, full, args.package, metadata,
                                   proofs_dir(root, args.artifacts), args.laws_module)["extracted"]
            except (OSError, ValueError, KeyError, subprocess.CalledProcessError):
                pass
            impact(root, out, cfg, revisions, current, args.json)
        return
    if args.action == "probe":
        with own(out).open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            session.log = out / "lawful.log"
            session.log.write_text("")
            probe(root, out, cfg, metadata, args.linters[0], args.package, (args.part or [None])[0])
        return
    artifacts = proofs_dir(root, args.artifacts)
    if artifacts.is_relative_to(out) or out.is_relative_to(artifacts) or root.is_relative_to(artifacts):
        raise ValueError("--artifacts must be a directory of its own, apart from the output "
                         "directory and containing no workspace")
    if not re.fullmatch(r"\w+(::\w+)*", args.laws_module):
        raise ValueError(f"--laws-module: not a module path: {args.laws_module!r}")
    with own(out).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        session.log = out / "lawful.log"
        session.log.write_text("")
        if args.action == "init":
            init(root, out, metadata, args.package, artifacts, args.laws_module, args.models)
            status("Finished", f"init (log: {session.log})")
            return
        if args.action == "coverage":
            result = pipeline("coverage", root, out, cfg, args.package, metadata, artifacts,
                              args.laws_module, args.part, args.law)
            if not result["extracted"]:
                raise ValueError("missing or stale extraction: rerun extract")
            before = source_inputs(root, out, artifacts)
            apart = source_inputs(root, out, artifacts, generated=False)
            try:
                coverage(root, out, cfg, metadata, result["packages"], args)
            finally:
                if args.write:
                    restamp(root, out, artifacts, before, apart)
            return
        if args.action == "audit":
            result = pipeline("audit", root, out, cfg, args.package, metadata, artifacts,
                              args.laws_module, None, args.law)
            if not result["extracted"]:
                raise ValueError("missing or stale extraction: rerun extract")
            audit(root, out, cfg, metadata, result, args)
            return
        result = pipeline(args.action, root, out, cfg, args.package, metadata, artifacts,
                          args.laws_module, args.part, args.law, args.module)
        if args.json:
            print(json.dumps(dict(result, output=str(out)), indent=2))
        elif args.action == "track-laws":
            for entry in result["packages"]:
                for impl in entry["impls"]:
                    status("Found", f"{impl['trait'].split('::')[-1]} for {impl['implementation']}")
                for module in entry["laws"]:
                    for law in module["laws"]:
                        status("Found", f"law {module['module']}::{law}")
        elif args.action == "status":
            for key in ("extracted", "proved"):
                good = result[key]
                status(key.capitalize(), "yes" if good else "no", "1;32" if good else "1;33")
        status("Finished", f"{args.action} (log: {session.log})")


def entry():
    """Run the command line, and report an error as one line."""
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"cargo lawful: {error}")
