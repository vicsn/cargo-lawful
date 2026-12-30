"""cargo lawful reduce on options and extractions made of text: what it tries, what the traces
alone decide, and how a trial is judged. None of it needs Charon, Aeneas or Lean."""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import cargo_lawful as lawful  # noqa: E402
from cargo_lawful import reducing  # noqa: E402

WORKSPACE = {"demo", "demo_store"}
PCFG = dict(
    charon=["--opaque=dep::Handle", "--include=core::option::_::map", "--include=core::option::_::zip",
            "--inline=demo::Scheme::check", "--include=demo_store::get", "--mir=elaborated",
            "--frobnicate"],
    aeneas=["-abstract-externals", "demo_store::tree::_::verify", "-abstract-externals", "dep::log"],
    silence=True)


def rows(*lines):
    return "".join("\t".join(line) + "\n" for line in lines)


class Options(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "trace.tsv").write_text(rows(
            ("fn", "holds", "demo.lawful.laws.holds", "demo::lawful::laws::holds", "src/lawful/laws.rs", "1", "2", ""),
            ("fn", "holds", "demo.core.option.Option.map", "core::option::{core::option::Option<T>}::map",
             "/rustc/option.rs", "1", "2", ""),
            ("external", "holds", "demo.Externals", "tree_Proof_verify", "demo_store::tree::{demo_store::tree::Proof<D>}::verify"),
            ("opaque_type", "holds", "demo.dep.Handle", "dep::Handle", "/cargo/dep.rs", "1", "1"),
            ("opaque_type", "holds", "demo.dep.Lock", "dep::Lock<T>", "/cargo/dep.rs", "2", "2")))
        self.reach = reducing.Reach([dict(path=self.root / "trace.tsv")],
                                    ["demo_store::tree::_::verify", "dep::log"])
        self.found, _ = reducing.candidates(PCFG, ["--opaque=dep::Lock"], {"--opaque=dep::Lock": "Aeneas reads its fields"},
                                            self.reach, WORKSPACE)
        self.by_option = {c["option"]: c for c in self.found}

    def test_the_options_that_assume_something_with_their_tiers(self):
        self.assertEqual({o: c["tier"] for o, c in self.by_option.items()}, {
            "-abstract-externals demo_store::tree::_::verify": "target",
            "-abstract-externals dep::log": "dependency",
            "silence-tracing = true": "dependency",
            "--include=core::option::_::map": "std",
            "--include=core::option::_::zip": "std",
            "--inline=demo::Scheme::check": "target",
            "--frobnicate": "target",
            "--opaque=dep::Handle": "dependency",
            "--opaque=dep::Lock": "dependency",
        })

    def test_what_the_traces_alone_decide(self):
        verdicts = {o: (reducing.static(c, self.reach) or [None])[0] for o, c in self.by_option.items()}
        self.assertEqual(verdicts, {
            # A law uses the first, so only a trial tells; none uses the second.
            "-abstract-externals demo_store::tree::_::verify": None,
            "-abstract-externals dep::log": "dead",
            "silence-tracing = true": None,
            "--include=core::option::_::map": "needed",
            # No law reaches it, but the package may not extract without it: a trial tells.
            "--include=core::option::_::zip": None,
            "--inline=demo::Scheme::check": None,
            "--frobnicate": "needed",
            "--opaque=dep::Handle": None,
            # cargo lawful derived it from a failure, which is the reason it stays.
            "--opaque=dep::Lock": "blocked",
        })
        self.assertIn("Aeneas reads its fields", reducing.static(self.by_option["--opaque=dep::Lock"], self.reach)[1])

    def test_the_options_of_a_trial(self):
        charon, aeneas, silent = reducing.without(
            PCFG, self.by_option["-abstract-externals demo_store::tree::_::verify"], ["demo_store::hash"])
        self.assertEqual(aeneas, ["-abstract-externals", "dep::log"])
        self.assertEqual(charon[-2:], ["--include=demo_store::tree::_::verify", "--include=demo_store::hash"])
        self.assertTrue(silent)
        charon, aeneas, silent = reducing.without(PCFG, self.by_option["silence-tracing = true"])
        self.assertEqual((charon, aeneas, silent), (PCFG["charon"], PCFG["aeneas"], False))
        charon, _, _ = reducing.without(PCFG, self.by_option["--inline=demo::Scheme::check"])
        self.assertNotIn("--inline=demo::Scheme::check", charon)

    def test_a_trial_has_the_options_of_its_package_or_part_alone(self):
        cfg = dict(charon=["--a"], aeneas=[], features=[], package={
            "demo": {"charon": ["--b"], "part": {"tree": {"charon": ["--c"]}}}, "other": {"charon": ["--d"]}})
        for name in ("demo", "demo.tree"):
            other = reducing.flattened(cfg, name, ["--x"], ["-y"], True)
            found = lawful.package_cfg(other, name + lawful.REDUCE)
            self.assertEqual((found["charon"], found["aeneas"], found["silence"]), (["--x"], ["-y"], True))
            self.assertEqual(lawful.package_cfg(other, "other")["charon"], ["--d"])


class Trials(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.out = Path(directory.name)
        self.entry = dict(package="demo", lib="Demo")

    def write(self, name, funs, external):
        target = self.out / "gen" / name
        target.mkdir(parents=True)
        (target / "Types.lean").write_text("import Demo\n")
        (target / "Funs.lean").write_text("".join(f"/-- [{path}]:\n    Source: 'a.rs' -/\ndef {body}\n\n"
                                                  for path, body in funs))
        (target / "FunsExternal.lean").write_text("".join(
            f"/-- [{path}]:\n    Source: 'b.rs' -/\nnoncomputable opaque f{i} : Nat\n\n"
            for i, path in enumerate(external)))

    def test_what_a_trial_changed(self):
        self.write("demo", [("demo::check", "check := verify"), ("demo::other", "other := 1"),
                            ("demo::gone", "gone := 3")], ["dep::log"])
        self.write("demo@reduce", [("demo::check", "check := tree.verify"), ("demo::other", "other := 1"),
                                   ("demo_store::tree::{demo_store::tree::Proof<D>}::verify", "tree.verify := 2")],
                   ["dep::log", "alloc::string::{impl alloc::string::ToString for T}::to_string",
                    "demo_store::hash", "dep::fmt::{impl core::fmt::Display for dep::D}::fmt"])
        same, changed, gained, introduced = reducing.compare(
            self.out, self.entry, {"demo_store::tree::_::verify"}, ["{impl core::fmt::Display for _}"],
            ["--opaque=demo::lost", "--include=dep::Thing"], {"demo", "demo_store"})
        self.assertFalse(same)
        self.assertEqual(changed, ["demo::check", "demo_store::tree::{demo_store::tree::Proof<D>}::verify"])
        self.assertEqual(gained, 1)
        self.assertEqual(dict(introduced), {
            "alloc::string::{impl alloc::string::ToString for T}::to_string": "std",
            "demo_store::hash": "target",
            "dep::fmt::{impl core::fmt::Display for dep::D}::fmt": "held",
            # A definition that lost its body, and what a repair of the trial left out.
            "demo::gone": "target", "demo::lost": "target"})

    def test_a_reduction_to_a_lower_tier_is_positive(self):
        std, target, dependency, held = (("a", t) for t in ("std", "target", "dependency", "held"))
        self.assertEqual(reducing.judge("target", []), "positive")
        self.assertEqual(reducing.judge("target", [std, dependency, held]), "positive")
        self.assertEqual(reducing.judge("target", [std, target]), "neutral")
        self.assertEqual(reducing.judge("dependency", [target]), "negative")
        self.assertEqual(reducing.judge("std", [std]), "neutral")
        self.assertEqual(reducing.judge("std", [held]), "positive")

    def test_the_tally_takes_what_costs_nothing(self):
        rows = [dict(entry="demo", tier="target", verdict="positive",
                     introduced=[("alloc::to_string", "std"), ("dep::fmt", "held")]),
                dict(entry="demo", tier="target", verdict="positive", introduced=[("alloc::to_string", "std")]),
                dict(entry="demo", tier="target", verdict="neutral", introduced=[("demo::hash", "target")]),
                dict(entry="demo", tier="std", verdict="dead"),
                dict(entry="demo", tier="dependency", verdict="blocked")]
        self.assertEqual(reducing.tally(rows), {"target": [3, 1], "dependency": [1, 1], "std": [1, 1]})

    def test_a_trial_is_kept(self):
        calls = []
        first = reducing.cached(self.out, "key", lambda: calls.append(1) or dict(verdict="positive"))
        again = reducing.cached(self.out, "key", lambda: calls.append(1) or dict(verdict="negative"))
        self.assertEqual((first["verdict"], again["verdict"], again["cached"], len(calls)),
                         ("positive", "positive", True, 1))


if __name__ == "__main__":
    unittest.main()
