"""How coverage/public.py links claims to production, on a traced workspace made of text files."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "coverage/public.py"
TARGET = "demo::formal::claims"
RULES = "demo::formal::environment::rules::"
CLAIMS = "src/formal/claims.rs"
RULES_RS = "src/formal/environment/rules.rs"

# Each claim, with the functions that it and they call.
CALLS = {
    "matches": ["check", "rules::check"],
    "binds": ["rules::check"],
    "decodes": ["rules::check", "rules::decode"],
    "decodes_only": ["rules::decode"],
    "chunk": ["check", "rules::chunk"],
    "rules::decode": ["rules::encode"],
}


def rustdoc():
    def function(name, line):
        return {"crate_id": 0, "name": name, "inner": {"function": {}},
                "span": {"filename": "src/lib.rs", "begin": [line, 0], "end": [line, 9]}}

    names = ["check", "encode", "decode"]
    index = {str(i): function(name, i) for i, name in enumerate(names, 1)}
    index["0"] = {"crate_id": 0, "name": "demo", "inner": {"module": {"items": [1, 2, 3]}}, "span": None}
    return {"root": 0, "index": index, "paths": {}}


def trace(calls):
    """The output of #claim_coverage for `calls`."""
    rows = []
    for claim in (c for c in calls if "::" not in c):
        seen, stack = [], [claim]
        while stack:
            function = stack.pop()
            if function in seen:
                continue
            seen.append(function)
            stack.extend(calls.get(function, []))
        for function in seen:
            rust, file, line = (
                (RULES + function[7:], RULES_RS, 1) if function.startswith("rules::")
                else (f"demo::{function}", "src/lib.rs", 1) if function == "check"
                else (f"{TARGET}::{function}", CLAIMS, 1))
            rows.append("\t".join([claim, function, rust, file, str(line), str(line),
                                   " ".join(calls.get(function, []))]))
    return "\n".join(rows) + "\n"


class Links(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "src/formal").mkdir(parents=True)
        (self.root / "Cargo.toml").write_text('[package]\nname = "demo"\n')
        (self.root / CLAIMS).write_text("".join(
            f"/// **{c}.**\n/// Public entrypoint: none.\n/// Depends 1% on trusted code.\npub fn {c}() -> bool {{\n}}\n"
            for c in CALLS if "::" not in c))
        (self.root / "doc.json").write_text(json.dumps(rustdoc()))
        self.excused = ["decodes_only"]
        self.tested, self.unlinked, self.helpers = {"decode": "decode"}, ["chunk"], []

    def run_script(self, *mode, calls=CALLS):
        tested = ", ".join(f'{{ model = "{RULES}{m}", function = "{f}" }}' for m, f in self.tested.items())
        (self.root / "lawful.toml").write_text(f"""
[[coverage.exceptions]]
module = "{TARGET}"
claims = {json.dumps(self.excused)}
reason = "the reason"
[[coverage.refinements]]
module = "{TARGET}"
claim = "matches"
model = "{RULES}check"
function = "check"
[[coverage.models]]
module = "{TARGET}"
tested = [{tested}]
unlinked = {json.dumps([RULES + m for m in self.unlinked])}
helpers = {json.dumps([RULES + m for m in self.helpers])}
""")
        (self.root / "trace.tsv").write_text(trace(calls))
        result = subprocess.run(
            [sys.executable, "-I", SCRIPT, "--claims", f"{TARGET}=trace.tsv", "--rustdoc", "doc.json",
             "--config", "lawful.toml", *mode],
            cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.stderr, "")
        return result.returncode, result.stdout

    def links(self):
        prefix = "/// Link to production: "
        lines = (self.root / CLAIMS).read_text().splitlines()
        return {lines[i + 2].split()[2][:-2]: line[len(prefix):]
                for i, line in enumerate(lines) if line.startswith(prefix)}

    def test_each_kind_of_link(self):
        code, out = self.run_script("--write")
        self.assertEqual(code, 0, out)
        self.assertEqual(self.links(), {
            "matches": "calls `check`.",
            "binds": "`check` proved (`matches`).",
            "decodes": "`check` proved (`matches`); `decode` TESTED ONLY.",
            "decodes_only": "`decode` TESTED ONLY; no proved link (the reason).",
            "chunk": "calls `check`; `chunk` MODEL ONLY.",
        })
        self.assertNotIn("Public entrypoint", (self.root / CLAIMS).read_text())
        self.assertEqual(self.run_script("--check")[0], 0)

    def test_a_stale_line_fails(self):
        self.run_script("--write")
        path = self.root / CLAIMS
        path.write_text(path.read_text().replace("TESTED ONLY", "proved", 1))
        code, out = self.run_script("--check")
        self.assertEqual(code, 1)
        self.assertIn("decodes: stale Link to production doc line", out)

    def test_an_undeclared_model_fails(self):
        self.tested = {}
        code, out = self.run_script()
        self.assertEqual(code, 1)
        self.assertIn(f"claims run {RULES}decode of a model file", out)

    def test_a_helper_is_declared_and_not_shown(self):
        calls = {**CALLS, "binds": ["rules::check", "rules::fits"]}
        self.assertEqual(self.run_script(calls=calls)[0], 1)
        self.helpers = ["fits"]
        code, out = self.run_script(calls=calls)
        self.assertEqual(code, 0, out)
        self.assertNotIn("fits", out)

    def test_a_tested_model_needs_an_exception(self):
        self.excused = []
        code, out = self.run_script()
        self.assertEqual(code, 1)
        self.assertIn("decodes_only: neither calls a public library function", out)

    def test_wrong_declarations_fail(self):
        good = self.tested
        for tested, helpers, error in [
            ({"encode": "missing"}, [], "stands for missing, which is no public library function"),
            ({}, ["absent"], "which no claim reaches"),
            ({"check": "check"}, [], "both a refinement bridge and in coverage.models"),
        ]:
            self.tested, self.helpers = {**good, **tested}, helpers
            code, out = self.run_script()
            self.assertEqual(code, 1)
            self.assertIn(error, out)


if __name__ == "__main__":
    unittest.main()
