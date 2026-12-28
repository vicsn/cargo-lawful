"""How audit/report.py links laws to production, on a traced workspace made of text files."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "audit/report.py"
TARGET = "demo::lawful::laws"
RULES = "demo::lawful::environment::rules::"
LAWS = "src/lawful/laws.rs"
RULES_RS = "src/lawful/environment/rules.rs"

# Each law, with the functions that it and they call.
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
    """The rows of #law_audit for `calls`."""
    rows = []
    for law in (c for c in calls if "::" not in c):
        seen, stack = [], [law]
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
                else (f"{TARGET}::{function}", LAWS, 1))
            rows.append("\t".join(["fn", law, function, rust, file, str(line), str(line),
                                   " ".join(calls.get(function, []))]))
    return "\n".join(rows) + "\n"


class Links(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "Cargo.toml").write_text('[package]\nname = "demo"\n')
        (self.root / "doc.json").write_text(json.dumps(rustdoc()))
        self.excused = ["decodes_only"]
        self.unlinked, self.helpers = ["chunk", "decode"], []

    def links(self, calls=CALLS):
        """The link of each law in the report, which is also what the report keeps for impact."""
        (self.root / "lawful.toml").write_text(f"""
[[coverage.exceptions]]
module = "{TARGET}"
laws = {json.dumps(self.excused)}
reason = "the reason"
[[coverage.refinements]]
module = "{TARGET}"
law = "matches"
model = "{RULES}check"
function = "check"
[[coverage.models]]
module = "{TARGET}"
unlinked = {json.dumps([RULES + m for m in self.unlinked])}
helpers = {json.dumps([RULES + m for m in self.helpers])}
""")
        (self.root / "trace.tsv").write_text(trace(calls))
        (self.root / "input.json").write_text(json.dumps({
            "workspace_root": str(self.root), "config_path": str(self.root / "lawful.toml"),
            "rustdoc": [str(self.root / "doc.json")],
            "packages": [{"package": "demo", "crate": "demo", "entries": [{
                "entry": "demo", "part": None, "lib": "Demo", "charon": [], "aeneas": [],
                "silence_tracing": False, "llbc": None, "drops": None,
                "traces": [{"kind": "law", "module": TARGET, "path": str(self.root / "trace.tsv")}],
            }]}],
        }))
        result = subprocess.run(
            [sys.executable, "-I", SCRIPT, "--input", "input.json", "--format", "json",
             "--links", "links.tsv"], cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        [package] = json.loads(result.stdout)["packages"]
        found = {law["name"]: law["link_to_production"] for law in package["laws"]}
        kept = dict(line.split("\t")[1:] for line in (self.root / "links.tsv").read_text().splitlines()
                    if line.startswith(TARGET + "\t"))
        self.assertEqual({law: link or "NONE" for law, link in found.items()}, kept)
        return found

    def test_each_kind_of_link(self):
        self.assertEqual(self.links(), {
            "matches": "calls `check`",
            "binds": "`check` proved (`matches`)",
            "decodes": "`check` proved (`matches`); `decode` MODEL ONLY",
            "decodes_only": "`decode` MODEL ONLY; no proved link (the reason)",
            "chunk": "calls `check`; `chunk` MODEL ONLY",
        })

    def test_a_helper_is_not_shown(self):
        self.helpers = ["fits"]
        found = self.links({**CALLS, "binds": ["rules::check", "rules::fits"]})
        self.assertEqual(found["binds"], "`check` proved (`matches`)")

    def test_a_law_without_a_link_has_none(self):
        self.excused = []
        self.assertEqual(self.links()["decodes_only"], "`decode` MODEL ONLY")
        self.assertEqual(self.links({"alone": []})["alone"], "")

    def test_the_links_of_other_modules_are_kept(self):
        (self.root / "links.tsv").write_text(f"other::lawful::laws\theld\tcalls `f`\n{TARGET}\tgone\tNONE\n")
        self.links()
        kept = (self.root / "links.tsv").read_text()
        self.assertIn("other::lawful::laws\theld\tcalls `f`\n", kept)
        self.assertNotIn("gone", kept)


if __name__ == "__main__":
    unittest.main()
