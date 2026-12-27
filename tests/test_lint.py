"""cargo lawful lint on small workspaces: one violation of each rule fails, and names it."""

import importlib.machinery
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "cargo-lawful"
loader = importlib.machinery.SourceFileLoader("cargo_lawful_lint", str(SCRIPT))
spec = importlib.util.spec_from_loader("cargo_lawful_lint", loader)
lawful = importlib.util.module_from_spec(spec)
loader.exec_module(lawful)

GATE = "#[cfg(any(test, lawful))]\nmod formal;\n"
PRODUCTION = "pub fn f() -> u8 {\n    1\n}\n"
FILES = {
    "Cargo.toml": '[package]\nname = "demo"\nversion = "0.1.0"\nedition = "2021"\n[workspace]\n',
    "Cargo.lock": 'version = 4\n\n[[package]]\nname = "demo"\nversion = "0.1.0"\n',
    "src/lib.rs": PRODUCTION + GATE,
    "src/formal.rs": "#![cfg_attr(lawful, allow(dead_code))]\n"
                     '#[path = "formal/claims.rs"]\nmod claims;\n'
                     '#[path = "formal/environment.rs"]\nmod environment;\n',
    "src/formal/claims.rs": '#[path = "claims/inputs.rs"]\nmod inputs;\n',
    "src/formal/claims/inputs.rs": "",
    "src/formal/environment.rs": "",
    "src/formal/README.md": "",
}


class Workspace(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.git("init", "-q")
        for name, text in {**FILES, "src/lib.rs": PRODUCTION}.items():
            self.write(name, text)
        self.git("add", "-A")
        self.git("-c", "user.name=a", "-c", "user.email=a@a", "commit", "-qm", "baseline")
        self.base = self.git("rev-parse", "HEAD").strip()
        self.write("src/lib.rs", FILES["src/lib.rs"])
        self.configure()

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True, text=True).stdout

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def configure(self, diff="", package=""):
        self.write("lawful.toml", f'version = "{lawful.VERSION}"\n{package}\n'
                                  f'[lint.diff]\nbaseline = "{self.base}"\n{diff}\n')

    def lint(self, *args):
        result = subprocess.run([sys.executable, SCRIPT, "lint", *args], cwd=self.root,
                                capture_output=True, text=True)
        return result.returncode, result.stdout + result.stderr


class Layout(Workspace):
    def test_a_module_that_follows_the_layout(self):
        code, out = self.lint("layout")
        self.assertEqual(code, 0, out)
        self.assertIn("1 formal modules follow the layout", out)

    def test_each_rule(self):
        opaque = '[package.demo]\naeneas = ["-abstract-externals", "demo::f"]\n'
        for name, text, error in [
            ("src/other/formal/claims.rs", "", "no formal.rs beside it"),
            ("src/other/formal.rs", "", "no formal/ directory beside it"),
            ("src/formal/proofs.rs", "", "not a role"),
            ("src/formal/attacker.rs", "", "the attacker belongs in claims/attacker.rs"),
            ("src/formal/environment_model.rs", "", "move it to environment/model.rs"),
            ("src/formal/environment/model.rs", "", "not declared by src/formal/environment.rs"),
            ("src/formal/environment.rs", "mod model;\n", "declares mod model but has no environment/"),
            ("src/formal/claims.rs", "mod inputs;\n", 'needs #[path = "claims/inputs.rs"]'),
            ("src/formal/claims/mod.rs", "", "not mod.rs"),
            ("src/formal/claims/Terms.rs", "", "not snake_case"),
            ("src/lib.rs", '#[cfg(feature = "fuzz")]\nmod formal;\n', "does not name lawful"),
            ("src/formal.rs", FILES["src/formal.rs"].split("\n", 1)[1], "needs #![cfg_attr(lawful"),
            ("lawful.toml", f'version = "{lawful.VERSION}"\n{opaque}', "no comment states the Assumption"),
        ]:
            with self.subTest(error):
                path = self.root / name
                before = path.read_text() if path.exists() else None
                self.write(name, text)
                code, out = self.lint("layout")
                self.assertEqual(code, 1)
                self.assertIn(error, out)
                path.unlink() if before is None else path.write_text(before)
                if path.parent.name in ("environment", "formal") and not any(path.parent.iterdir()):
                    path.parent.rmdir()
        self.assertEqual(self.lint("layout")[0], 0)


class Diff(Workspace):
    def test_gated_items_are_no_change(self):
        code, out = self.lint("diff")
        self.assertEqual(code, 0, out)
        self.assertIn("scanned 1 crates (1 production files)", out)

    def test_production_changes_fail(self):
        self.write("src/lib.rs", FILES["src/lib.rs"].replace("1", "2"))
        code, out = self.lint("diff")
        self.assertEqual(code, 1)
        self.assertIn("src/lib.rs: production change", out)
        self.assertEqual(self.lint("diff", "--report")[0], 0)
        self.write("src/lib.rs", PRODUCTION.replace("pub ", ""))
        self.assertIn("src/lib.rs: visibility change", self.lint("diff")[1])

    def test_ignored_features(self):
        self.write("src/lib.rs", PRODUCTION + '#[cfg(feature = "fuzz")]\npub fn g() {}\n')
        self.assertEqual(self.lint("diff")[0], 1)
        self.configure('ignored-features = ["fuzz"]')
        code, out = self.lint("diff")
        self.assertEqual(code, 0, out)

    def test_exemptions_are_a_ratchet(self):
        for exemption, name in (('exempt-crates = ["."]', "."), ('exempt-files = ["src/lib.rs"]', "src/lib.rs")):
            self.configure(exemption)
            self.write("src/lib.rs", PRODUCTION.replace("1", "2"))
            code, out = self.lint("diff")
            self.assertEqual(code, 0, out)
            self.write("src/lib.rs", PRODUCTION)
            code, out = self.lint("diff")
            self.assertEqual(code, 1)
            self.assertIn(f"STALE: {name} matches the baseline", out)

    def test_the_changes_of_a_pull_request_are_no_violation(self):
        changed = PRODUCTION.replace("1", "2")
        self.write("src/lib.rs", changed)
        self.git("add", "-A")
        self.git("-c", "user.name=a", "-c", "user.email=a@a", "commit", "-qm", "the pull request")
        request = self.git("rev-parse", "HEAD").strip()
        self.write("src/lib.rs", changed + GATE)
        self.assertEqual(self.lint("diff")[0], 1)
        for revisions in (request, f"{self.base}..{request}"):
            code, out = self.lint("diff", "--pr", revisions)
            self.assertEqual(code, 0, out)
            self.assertIn("0 crates differ", out)
        # Another change of production is still a violation, and so is the request left out.
        self.write("src/lib.rs", changed.replace("u8", "u16") + GATE)
        code, out = self.lint("diff", "--pr", request)
        self.assertEqual(code, 1)
        self.assertIn("src/lib.rs: production change", out)
        self.write("src/lib.rs", PRODUCTION + GATE)
        self.assertEqual(self.lint("diff", "--pr", request)[0], 1)
        self.assertIn("--pr is an option of lint diff", self.lint("layout", "--pr", request)[1])

    def test_a_pull_request_that_does_not_apply(self):
        self.write("src/lib.rs", PRODUCTION.replace("1", "2"))
        self.git("add", "-A")
        self.git("-c", "user.name=a", "-c", "user.email=a@a", "commit", "-qm", "upstream")
        self.write("src/lib.rs", PRODUCTION.replace("1", "3"))
        self.git("add", "-A")
        self.git("-c", "user.name=a", "-c", "user.email=a@a", "commit", "-qm", "the pull request")
        code, out = self.lint("diff", "--pr", "HEAD")
        self.assertEqual(code, 1)
        self.assertIn("do not apply to the baseline", out)

    def test_an_unknown_baseline_fails(self):
        self.base = "0" * 40
        self.configure()
        code, out = self.lint("diff")
        self.assertEqual(code, 1)
        self.assertIn("is not in this clone", out)


class Command(Workspace):
    def test_all_linters_that_are_configured(self):
        self.write("src/lib.rs", FILES["src/lib.rs"].replace("1", "2"))
        self.write("src/formal/proofs.rs", "")
        code, out = self.lint()
        self.assertEqual(code, 1)
        self.assertIn("lint layout diff failed", out)
        (self.root / "src/formal/proofs.rs").unlink()
        self.write("lawful.toml", f'version = "{lawful.VERSION}"\n')
        self.assertEqual(self.lint()[0], 0)
        self.assertIn("needs a table [lint.diff]", self.lint("diff")[1])
        self.assertIn("no linter spelling", self.lint("spelling")[1])


class Config(Workspace):
    def config(self, text):
        self.write("lawful.toml", f'version = "{lawful.VERSION}"\n{text}')
        return lawful.config(self.root)

    def test_malformed_tables(self):
        for text in ['backend = "anneal"\n', "[lint.diff]\n", "[lint.diff]\nbaseline = 1\n", "[lint.other]\n",
                     '[lint.diff]\nbaseline = "a"\nexempt = []\n',
                     '[lint.diff]\nbaseline = "a"\nexempt-files = "b"\n',
                     '[coverage]\nexceptions = "formal/exceptions.txt"\n',
                     '[[coverage.exceptions]]\nmodule = "m"\nclaims = ["c"]\n',
                     '[[coverage.models]]\nmodule = "m"\ntested = ["f"]\n']:
            with self.subTest(text), self.assertRaises(ValueError):
                self.config(text)

    def test_reports_and_comments_are_no_input_of_the_extraction(self):
        def digest(text):
            self.config(text)
            return lawful.extraction_config(self.root)

        plain = digest('charon = ["--include=a"]\n')
        self.assertEqual(plain, digest('# c\ncharon = ["--include=a"]\n[lint.diff]\nbaseline = "a"\n'
                                       '[coverage]\npackages = ["b"]\n'))
        self.assertNotEqual(plain, digest('charon = ["--include=b"]\n'))


if __name__ == "__main__":
    unittest.main()
