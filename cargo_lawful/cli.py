"""The command line of cargo lawful: one subcommand per command, each with the options it takes."""

import argparse
import contextlib
import fcntl
import json
from pathlib import Path
import re
import subprocess
import sys

from .config import BUNDLE, CONFIG, config, LAWS_MODULE, LINTERS, VERSION, workspace_flags
from .term import run, session, status
from .models import resolve, with_models
from .steps import own, pipeline, proofs_dir
from .initialize import init
from .auditing import audit
from .reducing import reduce
from .changes import impact, probe
from .linters import lint

# The commands that run the steps of the pipeline and report their result.
STEPS = ("track-laws", "status", "extract", "prove", "check")


def arguments():
    """The parser: the options that every command takes, those that select a part or a law, and
    those of each command."""
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("-p", "--package", action="append",
                        help="a workspace package (repeatable); default: the whole workspace")
    common.add_argument("--output-dir", type=Path,
                        help="a dedicated directory for what cargo lawful derives; default: lawful/ "
                        "in Cargo's target directory")
    common.add_argument("--artifacts", type=Path,
                        help="the directory of the proofs: those of a package are the Lean library "
                        "<dir>/<Lib>, written there when it has none; default: artifacts of "
                        "lawful.toml, relative to the workspace root")
    common.add_argument("--laws-module", default=LAWS_MODULE,
                        help="the module whose functions returning bool are laws, by the end of "
                        f"its path (default: {LAWS_MODULE})")
    common.add_argument("--models", type=Path, metavar="DIR", action="append",
                        help="a directory of models of dependencies in safe Rust, one crate per "
                        "model (or in its subdirectory models/); repeatable, no two may model the "
                        "same crate; default: [[models]] of lawful.toml")
    common.add_argument("-v", "--verbose", action="store_true",
                        help="show the output of Cargo, Charon, Aeneas and Lake")
    part = argparse.ArgumentParser(add_help=False)
    part.add_argument("--part", action="append", metavar="NAME",
                      help="only the part NAME of [package.<name>.part.NAME] (repeatable)")
    law = argparse.ArgumentParser(add_help=False)
    law.add_argument("--law", metavar="NAME",
                     help="only the package or part that holds the law NAME (or its full path), "
                     "and only its verdict")
    as_json = argparse.ArgumentParser(add_help=False)
    as_json.add_argument("--json", action="store_true", help="print the result as JSON on stdout")

    parser = argparse.ArgumentParser(prog="cargo lawful", description=__doc__)
    parser.add_argument("--version", action="version", version=f"cargo lawful {VERSION}")
    commands = parser.add_subparsers(dest="action", required=True, metavar="COMMAND")
    commands.add_parser("init", parents=[common],
                        help="write lawful.toml, derive its assumptions and extract with them")
    commands.add_parser("track-laws", parents=[common, as_json],
                        help="record the lawful implementations, the contracts and the laws")
    for name, text in (("status", "say whether the extraction and the proofs are current"),
                       ("extract", "translate the packages to Lean with Charon and Aeneas"),
                       ("check", "track-laws, extract and prove")):
        commands.add_parser(name, parents=[common, part, law, as_json], help=text)
    prove = commands.add_parser("prove", parents=[common, part, law, as_json],
                                help="build the proofs against the extraction")
    prove.add_argument("--module", metavar="NAME",
                       help="build only the module <Lib>.NAME of the proofs, such as Holds, which is "
                       "quick and checks no law")
    report = commands.add_parser("audit", parents=[common, law, as_json],
                                 help="export a report of the trusted code of each crate")
    report.add_argument("--format", choices=["md", "json", "pdf"], default="md",
                        help="the format of the report: md (default), json, or pdf, which needs "
                        "Typst and --output")
    report.add_argument("-o", "--output", type=Path,
                        help="write the report to PATH instead of stdout")
    report.add_argument("--reverse", action="store_true",
                        help="report instead the public functions that reach what the laws cover, "
                        "from a call graph that Dylint writes")
    report.add_argument("--only", default="", metavar="PREFIX",
                        help="with --reverse: only the public functions of the files under PREFIX")
    fewer = commands.add_parser("reduce", parents=[common, part, as_json],
                                help="tell which options that assume something the extraction does without")
    fewer.add_argument("--static", action="store_true",
                       help="only what the traces of the laws tell: no trial extraction")
    fewer.add_argument("--option", action="append", metavar="TEXT",
                       help="only the options that hold TEXT; may be repeated")
    fewer.add_argument("--depth", type=int, default=1, metavar="N",
                       help="include what a trial leaves opaque of the same tier and try again, "
                       "N times in all (default: 1)")
    fewer.add_argument("--timeout", type=int, default=900, metavar="SECONDS",
                       help="stop a trial extraction after SECONDS (default: 900)")
    linter = commands.add_parser("lint", parents=[common], help="run the linters")
    linter.add_argument("linters", nargs="*", choices=LINTERS, metavar="LINTER",
                        help=f"the linters to run, of {', '.join(LINTERS)}; default: all that "
                        "lawful.toml configures")
    linter.add_argument("--report", action="store_true",
                        help="print every difference from the baseline, exempt or not, and succeed")
    linter.add_argument("--pr", metavar="REV",
                        help="with diff: production must be that of the baseline after the changes "
                        "of the commit REV, or of the range A..B, as when a pull request is applied "
                        "to a branch that holds lawful modules")
    change = commands.add_parser("impact", parents=[common, as_json],
                                 help="list the production functions that a change touches")
    change.add_argument("revisions", nargs="?", metavar="BASE[..HEAD]",
                        help="the revisions to compare; default: the baseline of [lint.diff] and the "
                        "working tree")
    one = commands.add_parser("probe", parents=[common],
                              help="tell whether one function extracts")
    one.add_argument("target", metavar="TARGET",
                     help="<file>:<line> of a function, or a Charon pattern of one with -p")
    one.add_argument("--part", metavar="NAME",
                     help="with the options of the part NAME of [package.<name>.part.NAME]")
    return parser


def parse(argv):
    """The arguments, checked for what the parser can not say."""
    parser = arguments()
    args = parser.parse_args(argv)
    if args.action == "audit":
        if args.only and not args.reverse:
            parser.error("--only requires --reverse")
        if args.reverse and (args.law or args.json or args.output or args.format != "md"):
            parser.error("--reverse takes neither --law nor a format or an output")
    if not re.fullmatch(r"\w+(::\w+)*", args.laws_module):
        parser.error(f"--laws-module: not a module path: {args.laws_module!r}")
    return args


class Workspace:
    """The workspace a command runs on: its root, Cargo's metadata of it, and the output directory."""

    def __init__(self, args):
        self.metadata = json.loads(run(Path.cwd(), "cargo", "metadata", "--locked", "--no-deps",
                                       "--format-version", "1", capture=True))
        self.root = Path(self.metadata["workspace_root"])
        workspace_flags(self.root)
        self.out = (args.output_dir or Path(self.metadata["target_directory"]) / "lawful").resolve()
        if self.root.is_relative_to(self.out) or BUNDLE.is_relative_to(self.out):
            raise ValueError("choose a dedicated output directory")

    def config(self, args, missing_ok=False):
        """lawful.toml, with the features and the models that it leaves out."""
        return resolve(self.root, self.metadata,
                       with_models(config(self.root, missing_ok), args.models))

    def artifacts(self, args):
        """The directory of the proofs, which must be apart from the output and the workspace."""
        found = proofs_dir(self.root, args.artifacts)
        if (found.is_relative_to(self.out) or self.out.is_relative_to(found)
                or self.root.is_relative_to(found)):
            raise ValueError("--artifacts must be a directory of its own, apart from the output "
                             "directory and containing no workspace")
        return found

    @contextlib.contextmanager
    def locked(self, log=True):
        """Hold the lock of the output directory, one command at a time, with a fresh log."""
        with own(self.out).open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if log:
                session.log = self.out / "lawful.log"
                session.log.write_text("")
            yield


def run_lint(args, ws):
    """cargo lawful lint: the linters, which read the source alone."""
    own(ws.out)
    lint(ws.root, ws.out, config(ws.root), args.linters, args.report, args.pr)


def run_impact(args, ws):
    """cargo lawful impact: what a change touches, with the laws that reach it if the traces are
    current."""
    cfg = config(ws.root, missing_ok=True)
    revisions = args.revisions or cfg.get("lint", {}).get("diff", {}).get("baseline")
    if not revisions:
        raise ValueError(f"impact needs BASE or BASE..HEAD, or a baseline of [lint.diff] in {CONFIG}")
    with ws.locked(log=False):
        # The traces are of this source if the extraction they were taken from is current.
        current = False
        try:
            current = pipeline("extracted", ws.root, ws.out, ws.config(args), args.package, ws.metadata,
                               proofs_dir(ws.root, args.artifacts), args.laws_module)["extracted"]
        except (OSError, ValueError, KeyError, subprocess.CalledProcessError):
            pass
        impact(ws.root, ws.out, cfg, revisions, current, args.json)


def run_probe(args, ws):
    """cargo lawful probe: whether one function extracts."""
    cfg = ws.config(args, missing_ok=True)
    with ws.locked():
        probe(ws.root, ws.out, cfg, ws.metadata, args.target, args.package, args.part)


def run_init(args, ws):
    """cargo lawful init: the first lawful.toml of a workspace."""
    artifacts = ws.artifacts(args)
    with ws.locked():
        init(ws.root, ws.out, ws.metadata, args.package, artifacts, args.laws_module, args.models)
        status("Finished", f"init (log: {session.log})")


def current_extraction(action, args, ws, cfg, artifacts, parts):
    """The packages of a report over the extraction, which must be current."""
    result = pipeline(action, ws.root, ws.out, cfg, args.package, ws.metadata, artifacts,
                      args.laws_module, parts, args.law)
    if not result["extracted"]:
        raise ValueError("missing or stale extraction: rerun extract")
    return result


def run_audit(args, ws):
    """cargo lawful audit: the report of the trusted code of each crate, or with --reverse of
    the public functions that reach what the laws cover."""
    cfg, artifacts = ws.config(args), ws.artifacts(args)
    with ws.locked():
        result = current_extraction("audit", args, ws, cfg, artifacts, None)
        audit(ws.root, ws.out, cfg, ws.metadata, result, args)


def run_reduce(args, ws):
    """cargo lawful reduce: the options that assume something, and which of them can go."""
    cfg, artifacts = ws.config(args), ws.artifacts(args)
    with ws.locked():
        args.law = None
        result = current_extraction("audit", args, ws, cfg, artifacts, args.part)
        reduce(ws.root, ws.out, cfg, ws.metadata, artifacts, result, args)


def run_steps(args, ws):
    """The steps of the pipeline, and their result as JSON or as one line per thing found or
    checked."""
    cfg, artifacts = ws.config(args), ws.artifacts(args)
    with ws.locked():
        result = pipeline(args.action, ws.root, ws.out, cfg, args.package, ws.metadata, artifacts,
                          args.laws_module, getattr(args, "part", None), getattr(args, "law", None),
                          getattr(args, "module", None))
        if args.json:
            print(json.dumps(dict(result, output=str(ws.out)), indent=2))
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


COMMANDS = dict(lint=run_lint, impact=run_impact, probe=run_probe, init=run_init,
                audit=run_audit, reduce=run_reduce, **{step: run_steps for step in STEPS})


def main(argv=None):
    """Run one command. argv is what follows cargo lawful, by default that of the process, which
    Cargo starts as cargo-lawful lawful <arguments>."""
    if argv is None:
        argv = sys.argv[2:] if sys.argv[1:2] == ["lawful"] else sys.argv[1:]
    args = parse(argv)
    session.verbose = args.verbose
    COMMANDS[args.action](args, Workspace(args))


def entry():
    """Run the command line, and report an error as one line."""
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"cargo lawful: {error}")
