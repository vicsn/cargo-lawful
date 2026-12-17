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


if __name__ == "__main__":
    unittest.main()
