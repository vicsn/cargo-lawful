"""cargo lawful init's editing of lawful.toml and its options, without the tools."""

import importlib.machinery
import importlib.util
from pathlib import Path
import tempfile
import tomllib
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "cargo-lawful"
loader = importlib.machinery.SourceFileLoader("cargo_lawful", str(SCRIPT))
spec = importlib.util.spec_from_loader("cargo_lawful", loader)
lawful = importlib.util.module_from_spec(spec)
loader.exec_module(lawful)


def appended(text, options):
    with tempfile.TemporaryDirectory() as root:
        path = Path(root) / "lawful.toml"
        path.write_text(text)
        lawful.append_options(path, "charon", options, "added")
        return path.read_text()


class AppendOptions(unittest.TestCase):
    def test_multiline_keeps_comments(self):
        text = appended('charon = [\n  # why\n  "--include=a::*",\n]\n', ["--opaque=b::*"])
        self.assertIn("# why", text)
        self.assertEqual(tomllib.loads(text)["charon"], ["--include=a::*", "--opaque=b::*"])

    def test_inline_without_trailing_comma(self):
        text = appended('charon = ["--include=a::{impl x::T for y::S}"]\n[models]\n', ["--opaque=b"])
        self.assertEqual(tomllib.loads(text)["charon"],
                         ["--include=a::{impl x::T for y::S}", "--opaque=b"])

    def test_empty(self):
        self.assertEqual(tomllib.loads(appended("charon = []\n", ["x"]))["charon"], ["x"])

    def test_missing_key_goes_before_tables(self):
        text = appended('version = "1"\n\n[models]\ncrates = []\n', ["x"])
        self.assertEqual(tomllib.loads(text)["charon"], ["x"])
        self.assertEqual(tomllib.loads(text)["models"], {"crates": []})


class Names(unittest.TestCase):
    def test_law_includes(self):
        entry = dict(crate="child", impls=[
            dict(trait="parent::laws::LawfulToggle"), dict(trait="parent::LawfulOther"),
            dict(trait="child::LawfulLocal")])
        self.assertEqual(lawful.law_includes(entry), ["--include=parent::*", "--include=parent::laws::*"])

    def test_name_pattern(self):
        name = [{"Ident": ["krate", 0]}, {"Impl": {"Trait": 3}}, {"Ident": ["read", 0]}]
        self.assertEqual(lawful.name_pattern(name), "krate::_::read")


if __name__ == "__main__":
    unittest.main()
