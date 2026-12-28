"""The templates that cargo lawful init writes for the lawful implementations a workspace lacks.
It needs Cargo and rustfmt, and neither Charon, Aeneas nor Lean."""

import contextlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import cargo_lawful as lawful  # noqa: E402

# A crate with a lawful trait over a base, and three types that implement the base: one beside
# the trait, one in a crate that depends on it, and a generic one in a module of that crate.
FILES = {
    "Cargo.toml": '[workspace]\nmembers = ["traits", "types"]\nresolver = "2"\n',
    "Cargo.lock": 'version = 4\n\n[[package]]\nname = "traits"\nversion = "0.1.0"\n\n'
                  '[[package]]\nname = "types"\nversion = "0.1.0"\ndependencies = [\n "traits",\n]\n',
    "traits/Cargo.toml": '[package]\nname = "traits"\nversion = "0.1.0"\nedition = "2021"\n',
    "traits/src/lib.rs": '''pub trait Block {
    fn id(&self) -> u8;
}

pub trait LawfulBlock: Block {
    fn rebuild(id: u8) -> Self;

    fn round_trips(&self) -> bool
    where
        Self: Sized,
    {
        Self::rebuild(self.id()).id() == self.id()
    }
}

pub struct Local;

impl Block for Local {
    fn id(&self) -> u8 {
        0
    }
}
''',
    "types/Cargo.toml": '[package]\nname = "types"\nversion = "0.1.0"\nedition = "2021"\n\n[dependencies]\ntraits = { path = "../traits" }\n',
    "types/src/lib.rs": '''use traits::Block;

pub mod wide;

pub struct Plain(pub u8);

impl Block for Plain {
    fn id(&self) -> u8 {
        self.0
    }
}
''',
    "types/src/wide.rs": '''use traits::Block;

pub struct Wide<T>(pub T, pub u8);

impl<T> Block for Wide<T> {
    fn id(&self) -> u8 {
        self.1
    }
}
''',
    "lawful.toml": 'version = "VERSION"\n',
    ".gitignore": "target\n",
}
TEMPLATE = """\
/// Scaffolded by `cargo lawful init`: `{short}` implements `Block`. Replace
/// each `todo!()` with what production computes, then prove the trait laws with
/// `cargo lawful check`.
#[allow(unused_variables, reason = "a template of cargo lawful init")]
impl{generics} {trait} for {ty} {{
    fn rebuild(id: u8) -> Self {{
        todo!()
    }}
}}
"""


class Scaffold(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        for name, text in FILES.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text.replace("VERSION", lawful.VERSION))

    def scaffold(self):
        metadata = json.loads(subprocess.run(
            ["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"], cwd=self.root,
            check=True, capture_output=True, text=True).stdout)
        cfg = lawful.resolve(self.root, metadata, lawful.config(self.root))
        out = self.root / "target/lawful"
        out.mkdir(parents=True)
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            lawful.scaffold_impls(self.root, out, cfg, None)
        return stderr.getvalue()

    def read(self, name):
        return (self.root / name).read_text()

    def test_a_template_goes_beside_the_type_or_after_the_trait(self):
        said = self.scaffold()
        for line in ("LawfulBlock for traits::Local in traits/src/lib.rs",
                     "LawfulBlock for types::Plain in types/src/lawful.rs",
                     "LawfulBlock for types::wide::Wide in types/src/wide/lawful.rs"):
            self.assertIn("Scaffolded " + line, said)
        # After the trait, in the crate that defines both.
        self.assertIn("}\n\n" + TEMPLATE.format(short="Local", generics="", trait="LawfulBlock", ty="crate::Local")
                      + "\npub struct Local;", self.read("traits/src/lib.rs"))
        # Beside the type, in a module lawful that its file now declares.
        self.assertEqual(self.read("types/src/lawful.rs"),
                         "//! Implementations of lawful traits, scaffolded by `cargo lawful init`.\n\n"
                         + TEMPLATE.format(short="Plain", generics="", trait="traits::LawfulBlock",
                                           ty="super::Plain"))
        self.assertIn("mod lawful;", self.read("types/src/lib.rs"))
        # A generic implementation keeps its generics, and names what its parent module names.
        self.assertEqual(self.read("types/src/wide/lawful.rs"),
                         "//! Implementations of lawful traits, scaffolded by `cargo lawful init`.\n\n"
                         "use super::*;\n\n"
                         + TEMPLATE.format(short="Wide", generics="<T>", trait="traits::LawfulBlock",
                                           ty="Wide<T>"))
        self.assertIn("mod lawful;", self.read("types/src/wide.rs"))

    def test_a_type_that_has_the_implementation_gets_none(self):
        self.scaffold()
        before = {name: self.read(name) for name in ("traits/src/lib.rs", "types/src/lawful.rs")}
        self.assertEqual(self.scaffold_again(), "")
        self.assertEqual(before, {name: self.read(name) for name in before})

    def scaffold_again(self):
        shutil.rmtree(self.root / "target/lawful")
        return "".join(line for line in self.scaffold().splitlines(keepends=True) if "Scaffolded" in line)


if __name__ == "__main__":
    unittest.main()
