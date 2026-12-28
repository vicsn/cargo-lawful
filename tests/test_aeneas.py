"""End-to-end tests of the Charon/Aeneas backend on a parent and a child library.

The parent library (tests/aeneas/parent) states the law of `LawfulToggle` and a claim in its
module `formal::claims`; the child library (tests/aeneas/child) implements the law for `Switch`
and states a claim about it, compiled only with `cfg(lawful)`. tests/aeneas/proofs, the
directory of the proofs (--artifacts), proves them all. Each test runs `cargo lawful check` on a
copy of that workspace. They need the Charon and Aeneas release named in
tests/aeneas/lawful.toml and elan; Lake shares the checker's dependencies across runs.

Run with: python3 -m unittest discover -s tests -v
"""

import contextlib
import json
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


def lawful(root, *args, artifacts=True):
    """cargo lawful, with the proofs of the fixture, root/proofs, unless artifacts is false."""
    env = {**os.environ, "PATH": f"{CARGO_LAWFUL.parent}{os.pathsep}{os.environ['PATH']}"}
    given = ["--artifacts", str(root / "proofs")] if artifacts else []
    return subprocess.run(["cargo", "lawful", *args, *given], cwd=root, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class AeneasBackend(unittest.TestCase):
    def test_proves_the_law_of_the_child(self):
        with workspace_of(FIXTURE) as root:
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Proved LawfulToggle for child::Switch", result.stderr)
            self.assertIn("Proved claim parent::formal::claims::flip_twice", result.stderr)
            self.assertIn("Proved claim child::formal::claims::toggle_flips", result.stderr)

    def test_claim_coverage(self):
        with workspace_of(FIXTURE) as root:
            for action in ("track-claims", "extract"):
                result = lawful(root, action)
                self.assertEqual(result.returncode, 0, result.stderr)
            result = lawful(root, "coverage")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("all 2 claims", result.stdout)
            result = lawful(root, "coverage", "-p", "parent", "--check")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("stale doc comments", result.stdout)
            result = lawful(root, "coverage", "-p", "parent", "--write")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("/// Depends ", (root / "parent/src/formal/claims.rs").read_text())
            self.assertNotIn("/// Depends ", (root / "child/src/formal/claims.rs").read_text())
            # The lines that --write generates are no input of the extraction, which is still
            # current. Any other change of the source asks for a new one.
            result = lawful(root, "coverage")
            self.assertEqual(result.returncode, 0, result.stderr)
            with (root / "parent/src/lib.rs").open("a") as source:
                source.write("// changed\n")
            result = lawful(root, "coverage")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("rerun track-claims", result.stderr)

    def test_discovers_the_implementation_and_the_claims(self):
        with workspace_of(FIXTURE) as root:
            result = lawful(root, "track-claims", "--json")
            self.assertEqual(result.returncode, 0, result.stderr)
            packages = {p["package"]: p for p in json.loads(result.stdout)["packages"]}
            self.assertEqual(packages["parent"]["impls"], [])
            self.assertEqual(packages["parent"]["claims"],
                             [dict(module="parent::formal::claims", claims=["flip_twice"],
                                   assumes={})])
            [impl] = packages["child"]["impls"]
            self.assertEqual((impl["trait"], impl["implementation"]),
                             ("parent::LawfulToggle", "child::Switch"))
            # The child's claims are compiled only with cfg(lawful), which cargo lawful sets.
            self.assertEqual(packages["child"]["claims"],
                             [dict(module="child::formal::claims", claims=["toggle_flips"],
                                   assumes={})])

    def test_claims_module_names_the_module_of_the_claims(self):
        with workspace_of(FIXTURE) as root:
            result = lawful(root, "track-claims", "--json", "--claims-module", "laws")
            self.assertEqual(result.returncode, 0, result.stderr)
            packages = {p["package"]: p for p in json.loads(result.stdout)["packages"]}
            self.assertNotIn("parent", packages)
            self.assertEqual(packages["child"]["claims"], [])

    def test_requires_the_directory_of_the_proofs(self):
        with workspace_of(FIXTURE) as root:
            result = lawful(root, "track-claims", artifacts=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("--artifacts", result.stderr)

    def test_lawful_toml_names_the_directory_of_the_proofs(self):
        with workspace_of(FIXTURE) as root:
            (root / "proofs").rename(root / "lean")
            config = root / "lawful.toml"
            config.write_text(config.read_text() + 'artifacts = "lean"\n')
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check", artifacts=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Proved claim child::formal::claims::toggle_flips", result.stderr)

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
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("0 open contracts", result.stderr)
            self.assertNotIn("open goals in", result.stderr.replace("0 open goals in", ""))
            self.assertIn("Proved LawfulToggle for child::Switch", result.stderr)
            self.assertIn("Proved claim child::formal::claims::toggle_flips", result.stderr)
            self.assertIn("Proved claim parent::formal::claims::flip_twice", result.stderr)
            self.assertIn("theorem flip_twice.holds : claim% flip_twice",
                          (root / "proofs/Parent/Holds.lean").read_text())
            proofs = root / "proofs/Child"
            self.assertIn("lawful_auto", (proofs / "Holds.lean").read_text())
            self.assertIn("theorem toggle_flips.holds", (proofs / "Holds.lean").read_text())
            self.assertIn("@[step] theorem child.contract_toggle.spec", (proofs / "Contracts.lean").read_text())

    def test_rejects_a_false_contract(self):
        with workspace_of(FIXTURE) as root:
            source = root / "child/src/lib.rs"
            source.write_text(source.read_text().replace("t.on != s.on", "t.on == s.on"))
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Contracts.lean", result.stderr)

    def test_rejects_a_false_claim(self):
        with workspace_of(FIXTURE) as root:
            source = root / "child/src/formal/claims.rs"
            source.write_text(source.read_text().replace("s.toggle().on != s.on", "s.toggle().on == s.on"))
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Failed claim child::formal::claims::toggle_flips", result.stderr)

    def test_extract_tracks_the_claims_and_one_claim_or_module_is_built(self):
        with workspace_of(FIXTURE) as root:
            result = lawful(root, "extract")
            self.assertEqual(result.returncode, 0, result.stderr)
            result = lawful(root, "prove", "-p", "child", "--module", "Holds")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Built Child.Holds", result.stderr)
            self.assertNotIn("Proved", result.stderr)
            result = lawful(root, "status")
            self.assertIn("Proved no", result.stderr)
            result = lawful(root, "prove", "--claim", "toggle_flips")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Proved claim child::formal::claims::toggle_flips", result.stderr)
            self.assertNotIn("flip_twice", result.stderr)
            result = lawful(root, "prove", "--claim", "absent")
            self.assertIn("no tracked claim absent", result.stderr)
            result = lawful(root, "prove", "--part", "absent")
            self.assertIn("no part absent among the tracked parts: none", result.stderr)

    def test_a_package_that_does_not_extract_leaves_the_verdicts_of_the_others(self):
        with workspace_of(FIXTURE) as root:
            config = root / "lawful.toml"
            config.write_text(config.read_text() + '[package.child]\ncharon = ["--no-such-option"]\n'
                              '[package.parent]\ncharon = ["--include=parent::absent"]\n')
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Failed the extraction of child", result.stderr)
            self.assertIn("Proved claim parent::formal::claims::flip_twice", result.stderr)
            self.assertIn("the extraction of child failed; the rest is proved", result.stderr)
            self.assertIn("Unmatched --include=parent::absent names no item", result.stderr)

    def test_probe_and_the_impact_of_a_change(self):
        with workspace_of(FIXTURE) as root:
            source = root / "child/src/lib.rs"
            text = source.read_text()
            # The base revision toggles another way: the working tree is the fixture.
            source.write_text(text.replace("Switch { on: !self.on }", "Switch { on: self.on == false }"))
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@a", "commit", "-qm", "base"],
                           cwd=root, check=True)
            source.write_text(text)
            result = lawful(root, "impact", "HEAD", artifacts=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("No traces of claims", result.stdout)
            self.assertIn("<Switch as LawfulToggle>::toggle  child/src/lib.rs:17-19", result.stdout)
            result = lawful(root, "probe", "child/src/lib.rs:32", artifacts=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Extracts child::count_on", result.stderr)
            # A method of a trait implementation, which Charon starts from by the implementation.
            result = lawful(root, "probe", "child/src/lib.rs:17", artifacts=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Probing {impl parent::LawfulToggle for child::Switch}", result.stderr)
            self.assertIn("Extracts child::_::toggle", result.stderr)
            for action in ("check", "coverage"):
                result = lawful(root, action)
                self.assertEqual(result.returncode, 0, result.stderr)
            result = lawful(root, "impact", "HEAD")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotIn("matched by name", result.stdout)
            reached = result.stdout.split("Reached by no claim")[0]
            self.assertIn("<Switch as LawfulToggle>::toggle  child/src/lib.rs:17-19", reached)
            self.assertIn("1 claim of child::formal::claims runs it: toggle_flips", reached)
            # The lines that coverage --write generates in the doc comments ask for no new
            # extraction, and a later build resolves no dependency again.
            claims = root / "child/src/formal/claims.rs"
            before = claims.read_text()
            result = lawful(root, "coverage", "--write")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotEqual(claims.read_text(), before)
            result = lawful(root, "status")
            self.assertIn("Extracted yes", result.stderr)
            self.assertIn("Proved yes", result.stderr)
            result = lawful(root, "prove")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotIn("lake update", (root / "target/lawful/lawful.log").read_text())


if __name__ == "__main__":
    unittest.main()
