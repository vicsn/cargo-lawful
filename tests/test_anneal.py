"""End-to-end tests of the Anneal backend on a parent and a child module of one crate.

Anneal checks a crate without dependencies, so tests/anneal is one crate: the parent module states
the law of `LawfulToggle`, the child module implements it for the fieldless enum `Switch`, and
tests/anneal/proofs proves it. Each test runs `cargo lawful check` on a copy of the crate. They
need the cargo-anneal named in tests/anneal/lawful.toml, which runs on x86-64 Linux only, and
are skipped without it.

Run with: python3 -m unittest discover -s tests -p test_anneal.py -v
"""

import shutil
import subprocess
import unittest

from test_aeneas import lawful, workspace_of

FIXTURE = "anneal"


@unittest.skipUnless(shutil.which("cargo-anneal"), "cargo-anneal is not installed")
class AnnealBackend(unittest.TestCase):
    def test_proves_the_law_of_the_child(self):
        with workspace_of(FIXTURE) as root:
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Proved LawfulToggle for toggles::child::Switch", result.stderr)

    def test_rejects_a_child_that_breaks_the_law(self):
        with workspace_of(FIXTURE) as root:
            source = root / "src/child.rs"
            source.write_text(source.read_text().replace(
                "Switch::On => Switch::Off", "Switch::On => Switch::On"))
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Failed LawfulToggle for toggles::child::Switch", result.stderr)


if __name__ == "__main__":
    unittest.main()
