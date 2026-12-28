"""cargo lawful impact on a small workspace with traces made of text, and the helpers of impact,
probe and the diagnostics of extraction. None of them needs Charon, Aeneas or Lean."""

import contextlib
import importlib.machinery
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "cargo-lawful"
loader = importlib.machinery.SourceFileLoader("cargo_lawful_impact", str(SCRIPT))
spec = importlib.util.spec_from_loader("cargo_lawful_impact", loader)
lawful = importlib.util.module_from_spec(spec)
loader.exec_module(lawful)

CLAIMS = "demo::formal::claims"
BASE = """\
pub struct Store;

impl Store {
    /// Checks.
    pub fn check(&self, x: u8) -> bool {
        x < 3
    }

    pub fn decode(&self) -> u8 {
        1
    }

    /// Old comment.
    pub fn idle(&self) -> u8 {
        7
    }
}

pub fn free() -> u8 {
    1
}
"""
HEAD = BASE.replace("x < 3", "x < 4").replace("        1\n    }", "        2\n    }") \
    .replace("Old comment", "New comment") + """
impl Store {
    pub async fn put(&self) {}
}
"""
OPS = """\
use crate::Store;

impl Store {
    pub fn far(&self) -> u8 {
        2
    }
}

impl From<u8> for Store {
    fn from(_: u8) -> Self {
        Store
    }
}

impl From<&Store> for u8 {
    fn from(_: &Store) -> Self {
        3
    }
}
"""
BROKEN = {
    "Cargo.toml": '[workspace]\nmembers = ["demo", "broken"]\nresolver = "2"\n',
    "Cargo.lock": 'version = 4\n\n[[package]]\nname = "broken"\nversion = "0.1.0"\n\n'
                  '[[package]]\nname = "demo"\nversion = "0.1.0"\n',
    "demo/Cargo.toml": '[package]\nname = "demo"\nversion = "0.1.0"\nedition = "2021"\n',
    "demo/src/lib.rs": "pub mod formal;\n",
    "demo/src/formal.rs": "pub mod claims;\n",
    "demo/src/formal/claims.rs": "pub fn holds() -> bool {\n    true\n}\n",
    "broken/Cargo.toml": '[package]\nname = "broken"\nversion = "0.1.0"\nedition = "2021"\n',
    "broken/src/lib.rs": '#[cfg(lawful)]\ncompile_error!("not with cfg(lawful)");\n',
    "lawful.toml": 'version = "{version}"\nartifacts = "../proofs"\n',
    ".gitignore": "target\n",
}
FILES = {
    "Cargo.toml": '[package]\nname = "demo"\nversion = "0.1.0"\nedition = "2021"\n[workspace]\n',
    "Cargo.lock": 'version = 4\n\n[[package]]\nname = "demo"\nversion = "0.1.0"\n',
    "src/lib.rs": BASE,
    "src/formal/claims.rs": "",
    ".gitignore": "target\n",
}


def row(claim, rust, file, start, stop):
    return "\t".join([claim, rust.replace("::", "."), rust, file, str(start), str(stop), ""]) + "\n"


class Workspace(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.git("init", "-q")
        for name, text in FILES.items():
            self.write(name, text)
        self.base = self.commit("base")
        self.write("src/lib.rs", HEAD)
        self.write("src/formal/claims.rs", "// changed\n")

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True, text=True).stdout

    def commit(self, message):
        self.git("add", "-A")
        self.git("-c", "user.name=a", "-c", "user.email=a@a", "commit", "-qm", message)
        return self.git("rev-parse", "HEAD").strip()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


class Impact(Workspace):
    def traces(self):
        """What cargo lawful coverage leaves: the claim matches runs check, and binds runs a model
        that matches proves to do what check does."""
        coverage = self.root / "target/lawful/coverage"
        coverage.mkdir(parents=True)
        (self.root / "target/lawful/.cargo-lawful").touch()
        (coverage / "demo.formal.claims.tsv").write_text(
            row("matches", f"{CLAIMS}::matches", "src/formal/claims.rs", 1, 2)
            + row("matches", "demo::{demo::Store}::check", "src/lib.rs", 4, 7))
        (coverage / "public.tsv").write_text(
            f"{CLAIMS}\tmatches\tcalls `Store::check`\n"
            f"{CLAIMS}\tbinds\t`Store::check` proved (`matches`); `Store::decode` TESTED ONLY\n")
        self.write("lawful.toml", f'version = "{lawful.VERSION}"\n[[coverage.refinements]]\n'
                                  f'module = "{CLAIMS}"\nclaim = "matches"\n'
                                  'model = "demo::formal::environment::rules::check"\nfunction = "Store::check"\n')

    def impact(self, *args):
        result = subprocess.run([sys.executable, SCRIPT, "impact", *args], cwd=self.root,
                                capture_output=True, text=True)
        return result.returncode, result.stdout + result.stderr

    def test_the_functions_that_differ_without_a_configuration(self):
        code, out = self.impact(self.base, "--json")
        self.assertEqual(code, 0, out)
        report = json.loads(out)
        self.assertEqual(report["traces"], "none")
        self.assertEqual(report["only_comments"], 1)
        self.assertEqual(report["removed"], [])
        self.assertEqual(report["other_files"], ["src/formal/claims.rs"])
        self.assertEqual([(f["function"], f["lines"], f["is_async"]) for f in report["functions"]],
                         [("Store::check", [4, 7], False), ("Store::decode", [9, 11], False),
                          ("Store::put", [24, 24], True)])

    def test_the_claims_that_reach_them(self):
        self.traces()
        code, out = self.impact(self.base)
        self.assertEqual(code, 0, out)
        reached, unreached = out.split("Reached by no claim")
        self.assertIn("3 production functions differ", reached)
        self.assertIn("(1 more only in comments)", reached)
        self.assertIn("functions are matched by name", reached)
        self.assertIn("Store::check  src/lib.rs:4-7", reached)
        self.assertIn(f"1 claim of {CLAIMS} runs it: matches", reached)
        self.assertIn("1 more rely on it through the refinement matches: binds", reached)
        self.assertIn("Store::decode  src/lib.rs:9-11", unreached)
        self.assertIn("only tests compare it with the model that 1 claims run: binds", unreached)
        self.assertIn("Store::put  src/lib.rs:24-24  async", unreached)
        self.assertNotIn("idle", out)
        self.assertNotIn("free", out)

    def test_between_two_revisions_and_from_the_baseline(self):
        head = self.commit("head")
        self.write("src/lib.rs", BASE)
        code, out = self.impact(f"{self.base}..{head}")
        self.assertEqual(code, 0, out)
        self.assertIn("3 production functions differ", out)
        self.assertIn("needs BASE", self.impact()[1])
        self.write("lawful.toml", f'version = "{lawful.VERSION}"\n[lint.diff]\nbaseline = "{head}"\n')
        code, out = self.impact()
        self.assertEqual(code, 0, out)
        self.assertIn(f"2 production functions differ between {head} and the working tree", out)
        self.assertIn("(1 more only in comments)", out)
        self.assertIn("No longer there (a claim or a model that named one is out of date): Store::put of src/lib.rs", out)


class Probe(Workspace):
    def test_the_pattern_of_a_function_of_a_file(self):
        metadata = json.loads(subprocess.run(
            ["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"], cwd=self.root,
            check=True, capture_output=True, text=True).stdout)
        out = self.root / "target/lawful"
        out.mkdir(parents=True)
        self.write("src/store/mod.rs", "pub trait T {\n    fn f(&self) -> u8 {\n        1\n    }\n}\n")
        # Implementations away from their type: Charon names a method through its type, and a
        # method of a trait implementation through the implementation.
        self.write("src/store/ops.rs", OPS)
        with (self.root / "src/lib.rs").open("a") as source:
            source.write("pub mod store;\n")
        with (self.root / "src/store/mod.rs").open("a") as source:
            source.write("pub mod ops;\n")
        cfg = lawful.resolve(self.root, metadata, lawful.config(self.root, True))

        def pattern(target, selected=None):
            with contextlib.chdir(self.root), contextlib.redirect_stderr(io.StringIO()):
                package, found, function = lawful.probe_pattern(self.root, out, cfg, metadata, target, selected)
            return package["name"], found, function and function["is_async"]

        self.assertEqual(pattern("src/lib.rs:6"), ("demo", "demo::Store::check", False))
        self.assertEqual(pattern("src/lib.rs:20"), ("demo", "demo::free", False))
        self.assertEqual(pattern("src/lib.rs:24"), ("demo", "demo::Store::put", True))
        self.assertEqual(pattern("src/store/mod.rs:3"), ("demo", "demo::store::T::f", False))
        self.assertEqual(pattern("src/store/ops.rs:5"), ("demo", "demo::Store::far", False))
        self.assertEqual(pattern("src/store/ops.rs:11"),
                         ("demo", "{impl core::convert::From for demo::Store}", False))
        self.assertEqual(pattern("src/store/ops.rs:17"),
                         ("demo", "{impl core::convert::From for _}", False))
        self.assertEqual(pattern("crate::_::check", ["demo"]), ("demo", "demo::_::check", None))
        with self.assertRaisesRegex(ValueError, "no production function"):
            pattern("src/lib.rs:1")
        with self.assertRaisesRegex(ValueError, "one -p PACKAGE"):
            pattern("demo::free")


class Unselected(unittest.TestCase):
    """Without -p, a package that names no formal code need not compile with cfg(lawful)."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve() / "workspace"
        for name, text in BROKEN.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text.replace("{version}", lawful.VERSION))
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)

    def track(self, *args):
        result = subprocess.run([sys.executable, SCRIPT, "track-claims", *args], cwd=self.root,
                                capture_output=True, text=True)
        return result.returncode, result.stderr

    def test_a_package_without_formal_code_is_skipped_and_reported(self):
        code, output = self.track()
        self.assertEqual(code, 0, output)
        self.assertIn("Skipped broken", output)
        self.assertIn("Found claim demo::formal::claims::holds", output)

    def test_a_selected_package_must_compile(self):
        code, output = self.track("-p", "broken")
        self.assertNotEqual(code, 0)
        self.assertIn("not with cfg(lawful)", output)

    def test_a_package_that_names_formal_code_must_compile(self):
        with (self.root / "broken/src/lib.rs").open("a") as source:
            source.write("pub trait LawfulThing {}\n")
        code, output = self.track()
        self.assertNotEqual(code, 0)
        self.assertIn("cargo doc failed with cfg(lawful) on broken", output)


class Stamps(Workspace):
    def test_the_generated_doc_lines_are_no_input_once_written(self):
        out, proofs = self.root / "target/lawful", self.root / "proofs"
        claims = ("/// States it.\n/// Link to production: calls `Store::check`.\n"
                  "/// Depends 10% on formal code (statement 10%, assumptions 0%, plumbing 0%) of 9 lines.\n"
                  "pub fn holds() -> bool {\n    true\n}\n")
        self.write("src/formal/claims.rs", claims)
        self.write("lawful.toml", f'version = "{lawful.VERSION}"\n')
        before = lawful.source_inputs(self.root, out, proofs)
        apart = lawful.source_inputs(self.root, out, proofs, generated=False)
        for name in ("manifest.json", "extraction.json"):
            lawful.save(out / name, dict(inputs=dict(source=before, bundle="b")))
        # What coverage --write changes: the two lines.
        self.write("src/formal/claims.rs", claims.replace("calls", "runs").replace("10%", "20%"))
        lawful.restamp(self.root, out, proofs, before, apart)
        after = lawful.source_inputs(self.root, out, proofs)
        self.assertNotEqual(after, before)
        self.assertEqual(lawful.load(out / "manifest.json")["inputs"], dict(source=after, bundle="b"))
        self.assertEqual(lawful.load(out / "extraction.json")["inputs"]["source"], after)
        # Any other change leaves the stamps, so the extraction is stale.
        self.write("src/formal/claims.rs", claims.replace("true", "false"))
        lawful.restamp(self.root, out, proofs, after, apart)
        self.assertEqual(lawful.load(out / "manifest.json")["inputs"]["source"], after)


class Failures(unittest.TestCase):
    def test_a_failure_is_shown_without_progress_bars(self):
        stderr = io.StringIO()
        output = ("   Compiling a\n    Building [=====>   ] 3/9: a\r    Building [======>  ] 4/9: a\r"
                  "error: wrong\n\x1b[?25lTranslated functions:  [###---]  1/87 x\n"
                  "[\x1b[91mError\x1b[39m] Unreachable\n")
        with contextlib.redirect_stderr(stderr):
            lawful.show_failure(output)
        self.assertEqual(stderr.getvalue().splitlines()[:3], ["   Compiling a", "error: wrong", "[Error] Unreachable"])

    def test_the_options_that_other_packages_share(self):
        cfg = dict(package={"a": dict(charon=["--opaque=x::E", "--include=a::f"]),
                            "b": dict(charon=["--opaque=x::E"]), "c": dict(charon=["--include=c::g"])})
        self.assertEqual(lawful.shared_options(cfg, "d"), ["--opaque=x::E"])
        self.assertEqual(lawful.shared_options(cfg, "a"), [])

    def test_a_native_axiom_is_warned_of_before_the_build(self):
        with tempfile.TemporaryDirectory() as directory:
            proofs = Path(directory)
            (proofs / "Gen").mkdir()
            (proofs / "Gen/Funs.lean").write_text("theorem g : True := by native_decide\n")
            (proofs / "Holds.lean").write_text("-- bv_decide would do\ntheorem t : True := by\n  bv_decide\n")
            stderr = io.StringIO()
            with contextlib.redirect_stderr(stderr):
                lawful.native_axioms(proofs)
            self.assertIn("Holds.lean:3 uses bv_decide", stderr.getvalue())
            self.assertEqual(stderr.getvalue().count("Warning"), 1)


def name(*elements):
    return [dict(Impl={}) if e == "_" else dict(Ident=[e, 0]) for e in elements]


class Patterns(unittest.TestCase):
    CRATE = dict(
        fun_decls=[dict(item_meta=dict(name=name("dep", "rate", "_", "supports"))),
                   dict(item_meta=dict(name=name("demo", "check"))), None],
        trait_decls=[dict(item_meta=dict(name=name("dep", "Rate")), methods=[
            dict(skip_binder=dict(item_meta=dict(name=name("dep", "Rate", "limit"))))])])

    def test_elements(self):
        self.assertEqual(lawful.pattern_elements("a::{impl x::T for y::U<_>}::f"),
                         ["a", "{impl x::T for y::U<_>}", "f"])

    def test_matches(self):
        for pattern, expected in [
            ("dep::rate::_::supports", True), ("dep::rate::{impl dep::Rate for _}::supports", True),
            ("dep::rate", True), ("dep::*", True), ("dep::rate::supports", False),
            ("dep::rate::_::supports::more", False), ("dep::{impl T for U}", False),
        ]:
            with self.subTest(pattern):
                self.assertEqual(lawful.pattern_matches(pattern, name("dep", "rate", "_", "supports")), expected)

    def test_an_option_that_names_nothing(self):
        # An --inline that names nothing is no error: the functions it inlined are gone.
        options = ["--include=dep::Rate::supports", "--include=dep::Rate::limit", "--inline=demo::absent",
                   "--opaque=demo::absent", "--include=demo::gone", "--inline-mut-closures"]
        self.assertEqual(lawful.unmatched_patterns(options, self.CRATE),
                         [("--include=dep::Rate::supports", ["dep::rate::_::supports"]),
                          ("--include=demo::gone", [])])

    def test_hints(self):
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            lawful.hints("[Error] Breaks to outer loops are not supported yet")
            lawful.hints("error: Funs.lean:8:1: failed to synthesize instance of type class\n"
                         "  Discriminant Ordering ?m.15\n")
            lawful.hints("nothing known")
            # Aeneas names -ignore-drop-code, which lawful.toml rejects: say what it accepts.
            lawful.hints("[Error] Can not instantiate a type parameter with `dep::Error`: the trait object "
                         "type `(dyn core::error::Error + 'static)` may hide a type which implements `Drop`.")
        self.assertIn("--mir=elaborated", stderr.getvalue())
        self.assertIn("Discriminant instance", stderr.getvalue())
        self.assertIn("--opaque=dep::Error in charon", stderr.getvalue())
        self.assertEqual(stderr.getvalue().count("Hint"), 3)


class Sysroot(unittest.TestCase):
    def charon(self, lines):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        path = Path(directory.name) / "charon"
        path.write_text("".join(line + chr(10) for line in ["#!/bin/sh", *lines]))
        path.chmod(0o755)
        return path

    def test_the_library_of_miri_is_required(self):
        lawful.check_sysroot(self.charon(["echo /cache/miri-sysroot"]))
        missing = self.charon([
            'echo "warning: cargo miri setup failed; falling back to rustc\'s default sysroot" >&2',
            "echo 'help: run `rustup component add --toolchain nightly-x miri` to install it' >&2",
            "echo /toolchain"])
        with self.assertRaisesRegex(ValueError, "run rustup component add --toolchain nightly-x miri"):
            lawful.check_sysroot(missing)


if __name__ == "__main__":
    unittest.main()
