"""End-to-end tests of the Charon/Aeneas backend on a parent and a child library.

The parent library (tests/aeneas/parent) states the law of `LawfulToggle`; the child library
(tests/aeneas/child) implements it for `Switch`, and tests/aeneas/proofs proves it. Each test runs
`cargo lawful check` on a copy of that workspace. They need the Charon and Aeneas release named in
tests/aeneas/lawful.toml and elan; Lake shares the checker's dependencies across runs.

Run with: python3 -m unittest discover -s tests -v
"""

import contextlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
CARGO_LAWFUL = HERE.parent / "cargo-lawful"
FIXTURE = "aeneas"


@contextlib.contextmanager
def workspace_of(fixture):
    """A copy of tests/<fixture> in its own Git repository, as cargo lawful fingerprints Git
    files. The proofs are copied with it: a copy that lacks one would get an open goal."""
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory) / "workspace"
        shutil.copytree(HERE / fixture, root, ignore=shutil.ignore_patterns("target"))
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        yield root


def lawful(root, *args):
    env = {**os.environ, "PATH": f"{CARGO_LAWFUL.parent}{os.pathsep}{os.environ['PATH']}"}
    return subprocess.run(["cargo", "lawful", *args], cwd=root, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class AeneasBackend(unittest.TestCase):
    def test_proves_the_law_of_the_child(self):
        with workspace_of(FIXTURE) as root:
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Proved LawfulToggle for child::Switch", result.stderr)

    def test_discovers_only_the_child(self):
        with workspace_of(FIXTURE) as root:
            result = lawful(root, "track-claims", "--json")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('"trait": "parent::LawfulToggle"', result.stdout)
            self.assertIn('"implementation": "child::Switch"', result.stdout)
            self.assertNotIn('"package": "parent"', result.stdout)

    def test_rejects_a_child_that_breaks_the_law(self):
        with workspace_of(FIXTURE) as root:
            source = root / "child/src/lib.rs"
            source.write_text(source.read_text().replace(
                "Switch { on: !self.on }", "Switch { on: true }"))
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Failed LawfulToggle for child::Switch", result.stderr)

    def test_lawful_auto_proves_the_law_without_proofs(self):
        with workspace_of(FIXTURE) as root:
            shutil.rmtree(root / "proofs")
            config = root / "lawful.toml"
            config.write_text(config.read_text().split("[proofs]")[0])
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("0 open contracts", result.stderr)
            self.assertIn("0 open goals", result.stderr)
            self.assertIn("Proved LawfulToggle for child::Switch", result.stderr)
            proofs = root / "target/lawful/proofs/child"
            self.assertIn("lawful_auto", (proofs / "Holds.lean").read_text())
            self.assertIn("@[step] theorem child.contract_toggle.spec", (proofs / "Contracts.lean").read_text())

    def test_rejects_a_false_contract(self):
        with workspace_of(FIXTURE) as root:
            source = root / "child/src/lib.rs"
            source.write_text(source.read_text().replace("t.on != s.on", "t.on == s.on"))
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Contracts.lean", result.stderr)


if __name__ == "__main__":
    unittest.main()
