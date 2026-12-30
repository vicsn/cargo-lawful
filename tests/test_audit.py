"""Unit tests for audit/report.py (trusted-code audit report generation without Lean/Charon)."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "audit/report.py"


class AuditReport(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "src/lawful/environment").mkdir(parents=True)
        (self.root / "src/lawful/laws").mkdir(parents=True)
        (self.root / "Cargo.toml").write_text('[package]\nname = "demo"\n')
        (self.root / "lawful.toml").write_text("""\
version = "0.36.0"
release = "build-test"

[package.demo]
silence-tracing = true
charon = [
  "--opaque=dep::ExplicitOpaque",
  "--inline=core::cmp::PartialOrd::lt",
  "--include=core::option::_::unwrap",
  "--hide-traits=dep::UnusedTrait",
]
# Assumption, audited: metric_inc returns on every input and is deterministic.
aeneas = [
  "-abstract-externals", "dep::metrics::_::metric_inc",
  "-abstract-externals", "dep::metrics::_::metric_dec",
]
""")
        (self.root / "derived.json").write_text(json.dumps({
            "packages": {
                "demo": ["--opaque=dep::DerivedOpaque", "--hide-traits=dep::Other"],
            },
        }))
        (self.root / "drops.json").write_text(json.dumps({
            "verified": [{"type": "demo::Secret", "dropped_params": []}],
            "kept": [],
        }))
        (self.root / "demo.llbc").write_text(json.dumps({
            "translated": {
                "type_decls": [
                    {"def_id": 1, "item_meta": {"name": [
                        {"Ident": ["std", 0]}, {"Ident": ["sync", 0]},
                        {"Ident": ["lazy_lock", 0]}, {"Ident": ["LazyLock", 0]},
                    ]}, "kind": "Opaque"},
                ],
                "global_decls": [
                    {"def_id": 10, "item_meta": {"name": [
                        {"Ident": ["demo", 0]}, {"Ident": ["GLOBAL_TABLE", 0]},
                    ]}, "ty": {"Adt": {"id": 1}}},
                ],
            },
        }))
        (self.root / "audit.tsv").write_text("\n".join([
            "assumed_trait\tlaw_a\tdemo.AssumedHash\thash_ok\tdemo::lawful::AssumedHash::hash_ok\tsrc/lawful/environment/model.rs\t1\t5",
            "fn\tlaw_a\tdemo.lawful.laws.law_a\tdemo::lawful::laws::law_a\tsrc/lawful/laws.rs\t10\t20\tdemo.lawful.environment.model.step demo.prod_fn",
            "fn\tlaw_a\tdemo.lawful.environment.model.step\tdemo::lawful::environment::model::step\tsrc/lawful/environment/model.rs\t30\t40\tbytes.Bytes.len",
            "fn\tlaw_a\tdemo.prod_fn\tdemo::prod_fn\tsrc/lib.rs\t1\t30\t",
            "type\tlaw_a\tdemo.lawful.environment.model.State\tdemo::lawful::environment::model::State\tsrc/lawful/environment/model.rs\t3\t3\t",
            "fn\tlaw_a\tdemo.lawful.environment.model.State.Insts.Step\tdemo::lawful::environment::model::{impl demo::lawful::environment::model::Step<dep::T> for demo::lawful::environment::model::State<H>}\tsrc/lawful/environment/model.rs\t5\t8\t",
            "fn\tlaw_a\tbytes.Bytes.len\tbytes::Bytes::len\t/models/bytes/src/bytes.rs\t5\t9\t",
            "external\tlaw_a\tdemo.Externals\tdep_metrics_Gauge_metric_inc\t",
            "opaque_type\tlaw_a\tdemo.ExplicitOpaque\tdep::ExplicitOpaque\t/cargo/dep/src/lib.rs\t1\t1",
            "opaque_type\tlaw_a\tdemo.DerivedOpaque\tdep::DerivedOpaque\t/cargo/dep/src/lib.rs\t2\t2",
            "opaque_fn\tlaw_a\tdemo.some_opaque_fn\tdep::some_opaque_fn\t/cargo/dep/src/lib.rs\t3\t3",
            "fn\tlaw_b\tdemo.lawful.laws.law_b\tdemo::lawful::laws::law_b\tsrc/lawful/laws.rs\t50\t55\tdemo.prod_fn",
            "fn\tlaw_b\tdemo.prod_fn\tdemo::prod_fn\tsrc/lib.rs\t1\t30\t",
        ]) + "\n")

        self.manifest = {
            "workspace_root": str(self.root),
            "workspace_crates": ["demo"],
            "git_rev": "deadbeef",
            "cargo_lawful_version": "0.36.0",
            "release": "build-test",
            "proved": True,
            "lean_models": None,
            "lint_diff_baseline": "cafebabe",
            "models": [{
                "source": "https://github.com/vicsn/aeneas-models at 1234567",
                "crates": ["bytes"],
                "versions": {"bytes": {"locked": ["1.10.1"], "requirement": ">=1.0, <2.0"}},
            }],
            "config_path": str(self.root / "lawful.toml"),
            "derived_path": str(self.root / "derived.json"),
            "rustdoc": [],
            "packages": [{
                "package": "demo",
                "crate": "demo",
                "entries": [{
                    "entry": "demo",
                    "part": None,
                    "lib": "Demo",
                    "charon": [
                        "--opaque=dep::ExplicitOpaque",
                        "--inline=core::cmp::PartialOrd::lt",
                        "--include=core::option::_::unwrap",
                        "--hide-traits=dep::UnusedTrait",
                    ],
                    "aeneas": [
                        "-abstract-externals", "dep::metrics::_::metric_inc",
                        "-abstract-externals", "dep::metrics::_::metric_dec",
                    ],
                    "silence_tracing": True,
                    "llbc": str(self.root / "demo.llbc"),
                    "drops": str(self.root / "drops.json"),
                    "traces": [{
                        "kind": "law",
                        "module": "demo::lawful::laws",
                        "path": str(self.root / "audit.tsv"),
                    }],
                }],
            }],
        }
        (self.root / "input.json").write_text(json.dumps(self.manifest))

    def run_audit(self, *args):
        res = subprocess.run(
            [sys.executable, "-I", str(SCRIPT), "--input", str(self.root / "input.json"), *args],
            cwd=self.root, capture_output=True, text=True,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        return res.stdout

    def test_json_report_attributes_per_law_trust(self):
        data = json.loads(self.run_audit("--format", "json"))
        self.assertEqual(data["schema_version"], 1)
        self.assertTrue(data["metadata"]["proved"])
        [pkg] = data["packages"]
        by_name = {l["name"]: l for l in pkg["laws"]}

        law_a = by_name["law_a"]
        self.assertIn("statement", law_a["lawful_code"])
        self.assertIn("model", law_a["lawful_code"])
        self.assertEqual([m["crate"] for m in law_a["model_crates"]], ["bytes"])
        self.assertEqual(law_a["model_crates"][0]["files"][0]["file"], "src/bytes.rs")
        self.assertEqual([e["pattern"] for e in law_a["abstract_externals"]], ["dep::metrics::_::metric_inc"])
        self.assertIn("metric_inc returns", law_a["abstract_externals"][0]["comment"])
        opaque_sources = {o["rust"]: o["source"] for o in law_a["opaque_types"]}
        self.assertEqual(opaque_sources, {
            "dep::ExplicitOpaque": "explicit (lawful.toml)",
            "dep::DerivedOpaque": "derived (derived.json)",
        })
        self.assertEqual(law_a["opaque_fns_count"], 1)
        self.assertEqual(len(law_a["assumed_traits"]), 1)
        self.assertEqual(law_a["assumed_traits"][0]["trait"], "demo.AssumedHash")
        self.assertEqual([d["type"] for d in law_a["verified_drops"]], ["demo::Secret"])
        self.assertEqual(law_a["lazy_globals"], ["demo::GLOBAL_TABLE"])
        pkg_opts = {a["option"] for a in law_a["package_assumptions"]}
        self.assertIn("silence-tracing = true", pkg_opts)
        self.assertIn("--inline=core::cmp::PartialOrd::lt", pkg_opts)
        self.assertIn("--include=core::option::_::unwrap", pkg_opts)
        self.assertNotIn("--hide-traits=dep::UnusedTrait", pkg_opts)

        law_b = by_name["law_b"]
        self.assertEqual(law_b["abstract_externals"], [])
        self.assertEqual(law_b["model_crates"], [])
        self.assertEqual(law_b["opaque_types"], [])
        # A type and a trait implementation are named as such, not as functions.
        model = next(f for f in law_a["lawful_code"]["model"] if f["file"].endswith("model.rs"))
        self.assertEqual([(f["kind"], f["name"]) for f in model["functions"]],
                         [("type", "type State"), ("impl", "impl Step for State"), ("fn", "step")])

    def test_markdown_export_to_file(self):
        out_path = self.root / "report.md"
        self.run_audit("--format", "md", "-o", str(out_path))
        md = out_path.read_text()
        self.assertIn("# Lawful Audit Report: demo", md)
        self.assertIn("## Shared Trusted Computing Base", md)
        self.assertIn("### What Each Law Reaches", md)
        # One section: what holds for every law is said once, and an assumption where it is used.
        self.assertNotIn("Checklist", md)
        # Whose code each assumption is about: the abstracted function of a dependency, two
        # opaque types of it, and the options, of which one inlines the standard library.
        self.assertIn("`-abstract-externals` (about a dependency):", md)
        self.assertIn("(demo, about the standard library)", md)
        self.assertIn("**Assumptions:** 0 about target code, 4 about a dependency, 2 about the standard library.", md)
        self.assertEqual(md.count("metric_inc returns"), 1)
        self.assertEqual(md.count("silence-tracing = true"), 1)
        self.assertIn("`bytes`", md)
        self.assertIn("dep::metrics::_::metric_inc", md)
        self.assertNotIn("dep::metrics::_::metric_dec", md)
        self.assertIn("demo::Secret", md)
        self.assertIn("demo::GLOBAL_TABLE", md)
        self.assertIn("`type State` (3-3), `impl Step for State` (5-8), `step` (30-40)", md)

    @unittest.skipUnless(shutil.which("typst"), "the PDF needs Typst")
    def test_pdf_export(self):
        out_path = self.root / "report.pdf"
        self.run_audit("--format", "pdf", "-o", str(out_path))
        self.assertEqual(out_path.read_bytes()[:5], b"%PDF-")
        res = subprocess.run([sys.executable, "-I", str(SCRIPT), "--input", str(self.root / "input.json"),
                              "--format", "pdf"], cwd=self.root, capture_output=True, text=True)
        self.assertIn("--format pdf needs --output", res.stderr)


if __name__ == "__main__":
    unittest.main()
