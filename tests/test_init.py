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

    def test_opaque_pattern_is_simple(self):
        cfg = dict(aeneas=["-abstract-externals", "a::{impl a::X<@T> for a::Y<@T>}::f"])
        self.assertEqual(lawful.implied_opaque(cfg), ["--opaque=a::_::f"])


class Assumptions(unittest.TestCase):
    def test_without(self):
        cfg = dict(aeneas=["-split-files", "-abstract-externals", "a::f", "-x"])
        self.assertEqual(lawful.without_assumptions(cfg)["aeneas"], ["-split-files", "-x"])

    def test_write_replaces_and_keeps(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "lawful.toml"
            path.write_text('version = "1"\n# about\naeneas = [\n  # old\n  "-abstract-externals", "a::{impl X for Y]}::f",\n  "-x",\n]\n\n[models]\ncrates = []\n')
            cfg = dict(aeneas=["-abstract-externals", "a::{impl X for Y]}::f", "-x"])
            lawful.write_assumptions(path, cfg, ["b::g", "c::_::h"])
            text = path.read_text()
        import tomllib
        parsed = tomllib.loads(text)
        self.assertEqual(parsed["aeneas"], ["-x", "-abstract-externals", "b::g", "-abstract-externals", "c::_::h"])
        self.assertEqual(parsed["models"], {"crates": []})
        self.assertIn("# about", text)


class Defaults(unittest.TestCase):
    def test_minimal(self):
        with tempfile.TemporaryDirectory() as root:
            (Path(root) / "lawful.toml").write_text(f'version = "{lawful.VERSION}"\n')
            cfg = lawful.config(Path(root))
        self.assertEqual(cfg["release"], lawful.DEFAULT_RELEASE)
        self.assertIsNone(cfg["features"])
        self.assertIsNone(cfg["models"])


class Parts(unittest.TestCase):
    PART = '[package.a-b.part.tables]\nlaws = ["tables::laws"]\ncharon = ["--inline=a_b::f"]\n'

    def config(self, text):
        with tempfile.TemporaryDirectory() as root:
            (Path(root) / "lawful.toml").write_text(f'version = "{lawful.VERSION}"\n{text}')
            return lawful.config(Path(root))

    def entry(self, *modules):
        return dict(package="a-b", cargo="a-b", lib="AB", impls=[], contracts=[],
                    laws=[dict(module=m) for m in modules])

    def test_options_are_apart(self):
        cfg = self.config('charon = ["--x"]\n[package.a-b]\ncharon = ["--y"]\nfeatures = ["f"]\n' + self.PART)
        self.assertEqual(lawful.package_cfg(cfg, "a-b")["charon"], ["--x", "--y"])
        part = lawful.package_cfg(cfg, "a-b.tables")
        self.assertEqual((part["charon"], part["features"]), (["--x", "--inline=a_b::f"], ["f"]))

    def test_split(self):
        cfg = self.config(self.PART)
        whole, part = lawful.split_parts(cfg, self.entry("a_b::laws", "a_b::tables::laws"))
        self.assertEqual([m["module"] for m in whole["laws"]], ["a_b::laws"])
        self.assertEqual((part["package"], part["lib"], part["cargo"]), ("a-b.tables", "ABTables", "a-b"))
        self.assertEqual([m["module"] for m in part["laws"]], ["a_b::tables::laws"])

    def test_part_without_laws_fails(self):
        with self.assertRaisesRegex(ValueError, "hold no law"):
            lawful.split_parts(self.config(self.PART), self.entry("a_b::laws"))
        with self.assertRaisesRegex(ValueError, "must set laws"):
            self.config('[package.a-b.part.tables]\ncharon = []\n')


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


class Scaffold(unittest.TestCase):
    def test_imports(self):
        text = "use a::{b::Faults, N3f1};\npub(crate) use c::X;\n"
        self.assertTrue(lawful.imports(text, "N3f1"))
        self.assertTrue(lawful.imports(text, "X"))
        self.assertFalse(lawful.imports(text, "N5f1"))

    def test_insert_mod_before_tests(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "block.rs"
            path.write_text("pub struct Block;\n\n#[cfg(test)]\nmod tests {}\n")
            lawful.insert_mod(path, "lawful")
            lawful.insert_mod(path, "lawful")
            self.assertEqual(path.read_text(),
                             "pub struct Block;\n\nmod lawful;\n\n#[cfg(test)]\nmod tests {}\n")

    def test_source_text_keeps_indentation(self):
        with tempfile.TemporaryDirectory() as root:
            (Path(root) / "a.rs").write_text("trait T {\n    fn f(\n        x: u64,\n    ) -> u64;\n}\n")
            text = lawful.source_text(Path(root), "a.rs", [2, 5], [4, 13])
        self.assertEqual(text, "    fn f(\n        x: u64,\n    ) -> u64;")

    def test_generic_header(self):
        with tempfile.TemporaryDirectory() as root:
            (Path(root) / "a.rs").write_text(
                "impl<T, F: Fn() -> u8> Blocks for H<T, F>\nwhere\n    T: S,\n{\n    type B = u8;\n}\n")
            header = lawful.generic_header(Path(root), dict(filename="a.rs", begin=[1, 1],
                                                            end=[6, 1]), "LawfulX")
        self.assertEqual(header, "impl<T, F: Fn() -> u8> LawfulX for H<T, F>\nwhere\n    T: S,\n{")

    def test_public_path_follows_reexports(self):
        doc = dict(root=0, paths={"3": dict(path=["k", "faults", "N3f1"])}, index={
            "0": dict(name="k", visibility="public", inner=dict(module=dict(items=[1, 2]))),
            "1": dict(name="faults", visibility="default", inner=dict(module=dict(items=[3]))),
            "2": dict(name=None, visibility="public",
                      inner=dict(use=dict(id=3, name="N3f1", is_glob=False))),
            "3": dict(name="N3f1", visibility="public", inner=dict(struct={}))})
        self.assertEqual(lawful.public_path(doc, 3), "k::N3f1")



class Removed(unittest.TestCase):
    def test_the_advice_for_a_removed_key_is_recent(self):
        """An entry of REMOVED is deleted once it is older than the window: see CONTRIBUTING.md."""
        minor = lawful.version_tuple(lawful.VERSION)[1]
        for key, (since, _) in lawful.REMOVED.items():
            with self.subTest(key):
                self.assertLessEqual(minor - lawful.version_tuple(since)[1], lawful.REMOVED_WINDOW)


if __name__ == "__main__":
    unittest.main()
