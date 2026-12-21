"""The configuration of the models of dependencies in safe Rust, without the tools."""

import importlib.machinery
import importlib.util
from pathlib import Path
import re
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
        self.assertEqual(cfg["models"], {"path": "m", "crates": ["bytes"]})

    def test_git_needs_rev(self):
        with self.assertRaises(ValueError):
            configure('[models]\ngit = "https://example.com/m"\ncrates = ["bytes"]\n')

    def test_not_both(self):
        with self.assertRaises(ValueError):
            configure('[models]\npath = "m"\ngit = "g"\nrev = "r"\n')

    def test_unknown_key(self):
        with self.assertRaises(ValueError):
            configure('[models]\npath = "m"\nfeatures = []\n')

    def test_none(self):
        self.assertIsNone(configure("")["models"])

    def test_crates_optional(self):
        self.assertEqual(configure('[models]\npath = "m"\n')["models"], {"path": "m"})

    def test_crates_list(self):
        with self.assertRaises(ValueError):
            configure('[models]\npath = "m"\ncrates = "bytes"\n')


def model(directory, name, versions):
    (directory / name).mkdir(parents=True)
    (directory / name / "Cargo.toml").write_text(
        f'[package]\nname = "{name}"\nversion = "0.0.0"\n'
        f'[package.metadata.model]\nversions = "{versions}"\n')


class Directory(unittest.TestCase):
    """The model directory of [models] or --models, and the crates derived from it."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "ws"
        self.root.mkdir()
        (self.root / "Cargo.lock").write_text(
            'version = 4\n[[package]]\nname = "bytes"\nversion = "1.12.1"\n'
            '[[package]]\nname = "serde"\nversion = "1.0.0"\n')

    def tearDown(self):
        self.tmp.cleanup()

    def cfg(self, models, backend="aeneas"):
        return dict(features=[], backend=backend, models=models)

    def test_flat(self):
        flat = Path(self.tmp.name) / "flat"
        model(flat, "bytes", ">=1.12.1, <2")
        model(flat, "serde", ">=2")
        model(flat, "num-traits", "*")
        cfg = lawful.resolve(self.root, dict(packages=[]), self.cfg(dict(path="../flat")))
        self.assertEqual(cfg["models"]["crates"], ["bytes"])
        self.assertEqual(lawful.models_root(self.root, cfg), flat.resolve())

    def test_subdirectory(self):
        repo = Path(self.tmp.name) / "repo"
        model(repo / "models", "bytes", ">=1")
        cfg = lawful.resolve(self.root, dict(packages=[]), self.cfg(dict(path=str(repo))))
        self.assertEqual(cfg["models"]["crates"], ["bytes"])
        self.assertEqual(lawful.models_root(self.root, cfg), (repo / "models").resolve())

    def test_listed_crates_stay(self):
        flat = Path(self.tmp.name) / "flat"
        model(flat, "bytes", ">=1")
        cfg = lawful.resolve(self.root, dict(packages=[]), self.cfg(dict(path="../flat", crates=[])))
        self.assertEqual(cfg["models"]["crates"], [])

    def test_no_models_without_directory(self):
        cfg = lawful.resolve(self.root, dict(packages=[]), self.cfg(None))
        self.assertEqual(cfg["models"], {})

    def test_flag_replaces_location(self):
        flat = Path(self.tmp.name) / "flat"
        model(flat, "bytes", ">=1")
        cfg = lawful.with_models(self.cfg(dict(git="g", rev="r", crates=["bytes"])), flat)
        self.assertEqual(cfg["models"], dict(path=str(flat.resolve()), crates=["bytes"]))
        cfg = lawful.with_models(self.cfg(None), flat)
        self.assertEqual(cfg["models"], dict(path=str(flat.resolve())))

    def test_flag_needs_directory(self):
        with self.assertRaises(ValueError):
            lawful.with_models(self.cfg(None), Path(self.tmp.name) / "missing")

    def test_inputs_follow_model_files(self):
        flat = Path(self.tmp.name) / "flat"
        model(flat, "bytes", ">=1")
        cfg = lawful.resolve(self.root, dict(packages=[]), self.cfg(dict(path=str(flat))))
        before = lawful.model_inputs(self.root, cfg)
        (flat / "bytes" / "lib.rs").write_text("")
        self.assertNotEqual(lawful.model_inputs(self.root, cfg), before)


if __name__ == "__main__":
    unittest.main()
