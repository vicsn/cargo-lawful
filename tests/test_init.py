"""What cargo lawful derives of lawful.toml, without the tools."""

import importlib.machinery
import importlib.util
from pathlib import Path
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "cargo-lawful"
loader = importlib.machinery.SourceFileLoader("cargo_lawful", str(SCRIPT))
spec = importlib.util.spec_from_loader("cargo_lawful", loader)
lawful = importlib.util.module_from_spec(spec)
loader.exec_module(lawful)


class Implied(unittest.TestCase):
    def test_abstracted_is_opaque(self):
        cfg = dict(aeneas=["-split-files", "-abstract-externals", "a::_::f", "-abstract-externals", "b::g"])
        self.assertEqual(lawful.implied_opaque(cfg), ["--opaque=a::_::f", "--opaque=b::g"])


class Defaults(unittest.TestCase):
    def test_minimal(self):
        with tempfile.TemporaryDirectory() as root:
            (Path(root) / "lawful.toml").write_text(f'version = "{lawful.VERSION}"\n')
            cfg = lawful.config(Path(root))
        self.assertEqual(cfg["release"], lawful.DEFAULT_RELEASE)
        self.assertIsNone(cfg["features"])
        self.assertIsNone(cfg["models"])


class Names(unittest.TestCase):
    def test_law_includes(self):
        entry = dict(crate="child", impls=[
            dict(trait="parent::laws::LawfulToggle"), dict(trait="parent::LawfulOther"),
            dict(trait="child::LawfulLocal")])
        self.assertEqual(lawful.law_includes(entry), ["--include=parent::*", "--include=parent::laws::*"])

    def test_simple_pattern(self):
        self.assertEqual(lawful.simple_pattern("a::m::{a::m::T<&'0 S>, @S>}::f"), "a::m::_::f")

    def test_name_pattern(self):
        name = [{"Ident": ["krate", 0]}, {"Impl": {"Trait": 3}}, {"Ident": ["read", 0]}]
        self.assertEqual(lawful.name_pattern(name), "krate::_::read")


if __name__ == "__main__":
    unittest.main()
