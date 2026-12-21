"""The configuration of the models of dependencies in safe Rust, without the tools."""

import importlib.machinery
import importlib.util
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "cargo-lawful"
loader = importlib.machinery.SourceFileLoader("cargo_lawful", str(SCRIPT))
spec = importlib.util.spec_from_loader("cargo_lawful", loader)
lawful = importlib.util.module_from_spec(spec)
loader.exec_module(lawful)


def configure(text):
    with tempfile.TemporaryDirectory() as root:
        (Path(root) / "lawful.toml").write_text(f'version = "{lawful.VERSION}"\nrelease = "r"\n' + text)
        return lawful.config(Path(root))


class Versions(unittest.TestCase):
    def test_requirements(self):
        self.assertTrue(lawful.satisfies("1.12.1", ">=1.12.1, <2"))
        self.assertTrue(lawful.satisfies("1.99.0", ">=1.12.1, <2"))
        self.assertFalse(lawful.satisfies("1.11.0", ">=1.12.1, <2"))
        self.assertFalse(lawful.satisfies("2.0.0", ">=1.12.1, <2"))
        self.assertTrue(lawful.satisfies("0.2.19", "=0.2.19"))
        self.assertFalse(lawful.satisfies("0.2.20", "0.2.19"))


    def test_examples_name_this_version(self):
        """The README's examples and the fixtures name the version of cargo lawful, which each
        release bumps."""
        root = SCRIPT.parent
        for path in [root / "README.md", *root.glob("tests/*/lawful.toml")]:
            for found in re.findall(r'^version = "([^"]*)"', path.read_text(), re.M):
                self.assertEqual(found, lawful.VERSION, path)


class Config(unittest.TestCase):
    def test_path(self):
        cfg = configure('[models]\npath = "m"\ncrates = ["bytes"]\n')
        self.assertEqual(cfg["models"], [{"path": "m", "crates": ["bytes"]}])

    def test_several(self):
        cfg = configure('[[models]]\npath = "a"\n[[models]]\ngit = "g"\nrev = "r"\n')
        self.assertEqual(cfg["models"], [{"path": "a"}, {"git": "g", "rev": "r"}])

    def test_git_needs_rev(self):
        with self.assertRaises(ValueError):
            configure('[models]\ngit = "https://example.com/m"\ncrates = ["bytes"]\n')

    def test_not_both(self):
        with self.assertRaises(ValueError):
            configure('[models]\npath = "m"\ngit = "g"\nrev = "r"\n')

    def test_each_checked(self):
        with self.assertRaises(ValueError):
            configure('[[models]]\npath = "a"\n[[models]]\ncrates = ["bytes"]\n')

    def test_unknown_key(self):
        with self.assertRaises(ValueError):
            configure('[models]\npath = "m"\nfeatures = []\n')

    def test_none(self):
        self.assertIsNone(configure("")["models"])
        self.assertEqual(configure("[models]\n")["models"], [])

    def test_crates_optional(self):
        self.assertEqual(configure('[models]\npath = "m"\n')["models"], [{"path": "m"}])

    def test_crates_list(self):
        with self.assertRaises(ValueError):
            configure('[models]\npath = "m"\ncrates = "bytes"\n')


def model(directory, name, versions):
    (directory / name).mkdir(parents=True)
    (directory / name / "Cargo.toml").write_text(
        f'[package]\nname = "{name}"\nversion = "0.0.0"\n'
        f'[package.metadata.model]\nversions = "{versions}"\n')


class Directory(unittest.TestCase):
    """The model directories of [[models]] or --models, and the crates derived from them."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        self.root = self.dir / "ws"
        self.root.mkdir()
        (self.root / "Cargo.lock").write_text(
            'version = 4\n[[package]]\nname = "bytes"\nversion = "1.12.1"\n'
            '[[package]]\nname = "serde"\nversion = "1.0.0"\n')

    def tearDown(self):
        self.tmp.cleanup()

    def resolve(self, *sources, backend="aeneas"):
        cfg = dict(features=[], backend=backend, models=list(sources) if sources else None)
        return lawful.resolve(self.root, dict(packages=[]), cfg)

    def test_flat(self):
        flat = self.dir / "flat"
        model(flat, "bytes", ">=1.12.1, <2")
        model(flat, "serde", ">=2")
        model(flat, "num-traits", "*")
        cfg = self.resolve(dict(path="../flat"))
        self.assertEqual(lawful.model_crates(cfg), ["bytes"])
        self.assertEqual(lawful.models_root(self.root, cfg["models"][0]), flat.resolve())

    def test_subdirectory(self):
        repo = self.dir / "repo"
        model(repo / "models", "bytes", ">=1")
        cfg = self.resolve(dict(path=str(repo)))
        self.assertEqual(lawful.model_crates(cfg), ["bytes"])
        self.assertEqual(lawful.models_root(self.root, cfg["models"][0]), (repo / "models").resolve())

    def test_several_directories(self):
        model(self.dir / "a", "bytes", ">=1")
        model(self.dir / "b" / "models", "serde", "1")
        cfg = self.resolve(dict(path="../a"), dict(path="../b"))
        self.assertEqual([s["crates"] for s in cfg["models"]], [["bytes"], ["serde"]])

    def test_listed_crates_stay(self):
        model(self.dir / "flat", "bytes", ">=1")
        cfg = self.resolve(dict(path="../flat", crates=[]))
        self.assertEqual(lawful.model_crates(cfg), [])

    def test_no_models_without_directory(self):
        self.assertEqual(self.resolve()["models"], [])

    def test_conflict_derived(self):
        """Two directories that both model a locked crate: an error names the crate and both."""
        model(self.dir / "a", "bytes", ">=1")
        model(self.dir / "b", "bytes", ">=1.12")
        model(self.dir / "b", "serde", "1")
        with self.assertRaises(ValueError) as caught:
            self.resolve(dict(path="../a"), dict(path="../b"))
        message = str(caught.exception)
        self.assertIn("more than one model of the same crate: bytes in ../a, ../b", message)
        self.assertNotIn("serde", message)

    def test_conflict_listed(self):
        """Listed crates conflict too, even of a crate the workspace does not lock."""
        model(self.dir / "a", "rand", "*")
        model(self.dir / "b", "rand", "*")
        with self.assertRaises(ValueError) as caught:
            self.resolve(dict(path="../a", crates=["rand"]), dict(git="g", rev="r", crates=["rand"]))
        self.assertIn("rand in ../a, g at r", str(caught.exception))

    def test_conflict_resolved_by_listing(self):
        model(self.dir / "a", "bytes", ">=1")
        model(self.dir / "b", "bytes", ">=1")
        model(self.dir / "b", "serde", "1")
        cfg = self.resolve(dict(path="../a"), dict(path="../b", crates=["serde"]))
        self.assertEqual(lawful.model_crates(cfg), ["bytes", "serde"])

    def test_same_directory_twice(self):
        model(self.dir / "a", "bytes", ">=1")
        with self.assertRaises(ValueError):
            self.resolve(dict(path="../a"), dict(path=str(self.dir / "a")))

    def test_anneal_uses_none(self):
        model(self.dir / "a", "bytes", ">=1")
        self.assertEqual(lawful.model_crates(self.resolve(dict(path="../a"), backend="anneal")), [])

    def test_flag_replaces_directories(self):
        model(self.dir / "a", "bytes", ">=1")
        model(self.dir / "b", "serde", "1")
        cfg = lawful.with_models(dict(models=[dict(git="g", rev="r", crates=["bytes"])]),
                                 [self.dir / "a", self.dir / "b"])
        self.assertEqual(cfg["models"], [dict(path=str((self.dir / d).resolve())) for d in "ab"])
        self.assertIs(lawful.with_models(cfg, None), cfg)

    def test_flag_needs_directory(self):
        with self.assertRaises(ValueError):
            lawful.with_models(dict(models=None), [self.dir / "missing"])

    def test_inputs_follow_model_files(self):
        flat = self.dir / "flat"
        model(flat, "bytes", ">=1")
        cfg = self.resolve(dict(path=str(flat)))
        before = lawful.model_inputs(self.root, cfg)
        (flat / "bytes" / "lib.rs").write_text("")
        self.assertNotEqual(lawful.model_inputs(self.root, cfg), before)


@unittest.skipUnless(shutil.which("cargo"), "needs cargo")
class Command(unittest.TestCase):
    """cargo lawful stops with one line, before it runs any tool, when two model directories
    model the same crate."""

    def run_lawful(self, root, *args):
        return subprocess.run([sys.executable, str(SCRIPT), "lawful", *args], cwd=root,
                              capture_output=True, text=True)

    def test_conflicts(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            root = tmp / "ws"
            (root / "dep" / "src").mkdir(parents=True)
            (root / "src").mkdir()
            (root / "Cargo.toml").write_text(
                '[package]\nname = "ws"\nversion = "0.1.0"\nedition = "2021"\n'
                '[dependencies]\ndep = { path = "dep" }\n[workspace]\n')
            (root / "src" / "lib.rs").write_text("")
            (root / "dep" / "Cargo.toml").write_text(
                '[package]\nname = "dep"\nversion = "0.1.0"\nedition = "2021"\n')
            (root / "dep" / "src" / "lib.rs").write_text("")
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True,
                           capture_output=True)
            for d in ("a", "b"):
                model(tmp / d, "dep", ">=0.1")
            base = f'version = "{lawful.VERSION}"\nartifacts = "../proofs"\n'
            (root / "lawful.toml").write_text(base)
            for args, names in [(["--models", "../a", "--models", "../b"],
                                 (str(tmp / "a"), str(tmp / "b"))),
                                ([], ("../a", "../b"))]:
                if not args:
                    (root / "lawful.toml").write_text(
                        base + '[[models]]\npath = "../a"\n[[models]]\npath = "../b"\n')
                with self.subTest(args=args):
                    result = self.run_lawful(root, "status", *args)
                    self.assertEqual(result.returncode, 1)
                    self.assertEqual(result.stdout, "")
                    self.assertNotIn("Traceback", result.stderr)
                    self.assertEqual(result.stderr.strip().splitlines(), [
                        f"cargo lawful: more than one model of the same crate: dep in "
                        f"{names[0]}, {names[1]}. List crates in each [[models]] of lawful.toml "
                        "so that each crate has one model"])
                    self.assertFalse((root / "target" / "lawful").exists())
            # Listing the crates of one directory settles the conflict: status gets past the
            # check of the models and fails later, if at all, for another reason.
            (root / "lawful.toml").write_text(
                base + '[[models]]\npath = "../a"\n[[models]]\npath = "../b"\ncrates = []\n')
            result = self.run_lawful(root, "status")
            self.assertNotIn("more than one model", result.stderr)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
