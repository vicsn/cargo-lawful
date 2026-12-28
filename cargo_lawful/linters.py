"""cargo lawful lint: the layout of lawful modules and the diff of production with a baseline."""

import os
from pathlib import Path
import subprocess
import sys

from .config import BUNDLE, CONFIG, LINTERS
from .term import status

def baseline_with(root, out, baseline, pr):
    """The tree of the baseline after the changes of a pull request: of the commit pr, or of the
    range A..B. Production must then be that of this tree, so the only changes of production are
    those of the pull request."""
    first, given, last = pr.partition("..")
    if not given:
        first, last = f"{pr}^", pr
    top = Path(subprocess.run(["git", "rev-parse", "--show-toplevel"], cwd=root, check=True,
                              capture_output=True, text=True).stdout.strip())
    index = out / "lint-pr.index"
    index.unlink(missing_ok=True)
    env = {**os.environ, "GIT_INDEX_FILE": str(index)}

    def git(*args, stdin=None):
        result = subprocess.run(["git", *args], cwd=top, env=env, capture_output=True, input=stdin)
        if result.returncode:
            raise ValueError(f"git {' '.join(args)}: {result.stderr.decode(errors='replace').strip()}")
        return result.stdout

    try:
        git("read-tree", baseline)
        patch = git("diff", "--binary", "--no-renames", "--no-ext-diff", first, last)
        if not patch.strip():
            raise ValueError(f"--pr {pr}: the pull request changes nothing")
        try:
            git("apply", "--cached", "--3way", "--whitespace=nowarn", "-", stdin=patch)
            return git("write-tree").decode().strip()
        except ValueError as error:
            raise ValueError(f"the changes of {pr} do not apply to the baseline {baseline}: merge "
                             f"upstream and set the baseline to it instead ({error})") from None
    finally:
        index.unlink(missing_ok=True)


def lint(root, out, cfg, linters, report, pr=None):
    """Run the linters, all that lawful.toml configures by default. They read the source alone:
    neither an extraction nor proofs."""
    diff = cfg.get("lint", {}).get("diff")
    if "diff" in linters and not diff:
        raise ValueError(f"lint diff needs a table [lint.diff] with a baseline in {CONFIG}")
    if pr and (linters or ["diff"]) != ["diff"] and "diff" not in linters:
        raise ValueError("--pr is an option of lint diff")
    failures = []
    for linter in linters or [name for name in LINTERS if name != "diff" or diff]:
        if linter == "layout":
            command, env = [sys.executable, "-I", BUNDLE / "lint/layout.py", root], {}
        else:
            command = ["cargo", "run", "--quiet", "--release", "--locked",
                       "--manifest-path", BUNDLE / "lint/diff/Cargo.toml",
                       "--target-dir", out / "lint", "--", "--base",
                       baseline_with(root, out, diff["baseline"], pr) if pr else diff["baseline"]]
            for option, key in (("--ignore-feature", "ignored-features"),
                                ("--exempt-crate", "exempt-crates"), ("--exempt-file", "exempt-files")):
                command += [arg for value in diff.get(key, []) for arg in (option, value)]
            command += ["--report"] if report else []
            env = dict(RUSTFLAGS="")
        code = subprocess.run([str(a) for a in command], cwd=root, env={**os.environ, **env}).returncode
        status("Passed" if not code else "Failed", f"lint {linter}", "1;31" if code else "1;32")
        if code:
            failures.append(linter)
    if failures:
        raise ValueError(f"lint {' '.join(failures)} failed")
