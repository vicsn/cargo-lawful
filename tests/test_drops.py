"""Which drops cargo lawful verifies to have no effect (drops.py), on the translation by Charon of the
crate tests/drops. It needs the Charon release named in tests/aeneas/lawful.toml."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from cargo_lawful import drops  # noqa: E402

CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "hax/tools/aeneas"
RELEASE = CACHE / tomllib.loads((HERE / "aeneas/lawful.toml").read_text())["release"]


def translate(*options):
    with tempfile.TemporaryDirectory() as directory:
        llbc = Path(directory) / "drops.llbc"
        subprocess.run([RELEASE / "charon", "cargo", "--preset=aeneas", "--dest-file", llbc, *options],
                       cwd=HERE / "drops", env={**os.environ, "CARGO_TARGET_DIR": f"{directory}/target"},
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return json.loads(llbc.read_bytes())["translated"] if llbc.exists() else None


class Drops(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        code = drops.Destructors(translate("--extract-opaque-bodies"))
        found = drops.verdicts(lambda starts: translate("--extract-opaque-bodies", *starts),
                               {p for n in code.drop_impls() if (p := code.type_path(n)) and p.startswith("drops::")}, ())
        cls.reasons = {path: str(v) for path, v in found.items() if isinstance(v, Exception)}
        cls.verdicts = {path: v for path, v in found.items() if path not in cls.reasons}
        cls.uses = {name: drops.Destructors(translate(f"--start-from=drops::uses::{name}"))
                    for name in ("safe", "direct", "hidden", "cyclic", "safe_through_function", "through_function", "through_method",
                                  "through_provided_method", "through_clause", "through_constant",
                                  "through_trait_constant", "through_provided_pointer")}

    def test_verdicts(self):
        source = (HERE / "drops/src/lib.rs").read_text()
        kept = re.findall(r"^        (\w+)\[.*\|self\|", source, re.M) + ["CallsParameter"]
        self.assertEqual(len(kept), 34)
        for name in kept:
            with self.subTest(name):
                self.assertIn(f"drops::kept::{name}", self.reasons)
        self.assertEqual({n: v for n, v in self.verdicts.items() if n.startswith("drops::")}, {
            "drops::pure::Array": set(), "drops::pure::Nested": set(), "drops::pure::Reads": set(),
            "drops::pure::Secret": {0}})

    def test_reasons(self):
        for name, reason in {
                "WritesBorrow": "may write memory", "WritesEither": "may write memory",
                "WritesThroughVariable": "stores a pointer|may write memory", "Panics": "may panic",
                "Overflows": "may overflow", "Divides": "may (overflow|panic)", "Loops": "may not end|without an end",
                "LoopsSometimes": "may not end", "LoopsAgain": "may not end", "LoopsOnStale": "may not end", "LoopsOnCopy": "unknown iterator",
                "WritesThroughEither": "one of several variables",
                "DropsPointer": "not known to be of this type", "LoopsOnUnion": ".",
                "LoopsOnForged": "type of a pointer", "LoopsOnCast": "type of a pointer",
                "DropsBorrowed": "not its own", "WritesUnion": "may write memory", "Recurses": "too many calls",
                "CallsPointer": "function pointer", "CallsParameter": "depends on the type",
                "DropsAnother": "may write memory", "TooLong": "bytes of a value"}.items():
            with self.subTest(name):
                self.assertRegex(self.reasons[f"drops::kept::{name}"], reason)

    def test_uses(self):
        for name, crate in self.uses.items():
            with self.subTest(name):
                numbers = {crate.path(t["item_meta"]["name"]): n for n, t in crate.types.items()}
                secret = numbers["drops::pure::Secret"]
                pure = {numbers[n]: found for n, found in self.verdicts.items() if n in numbers}
                known = {n: crate.path(crate.types[n]["item_meta"]["name"]) in {*self.verdicts, *self.reasons}
                         for n in drops.arguments(crate, {secret: [0]})}
                self.assertEqual(drops.unsafe_instances(crate, pure, known),
                                 set() if name.startswith("safe") else {secret})

    def test_a_type_that_charon_does_not_find(self):
        found = drops.verdicts(lambda starts: translate("--extract-opaque-bodies", *starts),
                               ["drops::pure::Array"], ["drops::pure::Absent"])
        self.assertIsInstance(found["drops::pure::Array"], drops.Unverified)

    def test_an_opaque_argument(self):
        """The fields of an opaque type are not known, nor whether their drops have effects."""
        crate = translate("--start-from=drops::uses::safe")
        code = drops.Destructors(crate)
        numbers = {code.type_path(n): n for n in code.types}
        secret, array = numbers["drops::pure::Secret"], numbers["drops::pure::Array"]
        known = dict.fromkeys(drops.arguments(code, {secret: [0]}), False)
        self.assertEqual(drops.unsafe_instances(code, {secret: {0}}, known), set())
        code.types[array]["kind"] = "Opaque"
        self.assertEqual(drops.unsafe_instances(code, {secret: {0}}, known), {secret})

    def test_a_crate_named_like_the_standard_library(self):
        """Its functions are not those of the standard library."""
        crate = translate("--extract-opaque-bodies", "--start-from={impl core::ops::drop::Drop for drops::pure::Secret}")
        def verify():
            code = drops.Destructors(crate)
            [impl] = [i for n, i in code.drop_impls().items() if code.type_path(n) == "drops::pure::Secret"]
            return code.verify(impl, {*code.unimplemented, *map(code.type_path, code.types)})
        self.assertEqual(verify(), {0})
        [decl] = [f for f in crate["fun_decls"] if f and drops.Crate.path(None, f["item_meta"]["name"]) == "core::mem::size_of"]
        decl["item_meta"]["name"][0]["Ident"][1] = 1
        self.assertRaises(drops.Unverified, verify)

    def test_a_statement_of_two_kinds(self):
        crate = translate("--extract-opaque-bodies")
        code = drops.Destructors(crate)
        [impl] = [i for n, i in code.drop_impls().items()
                  if code.path(code.types[n]["item_meta"]["name"]) == "drops::kept::Panics"]
        body = code.funs[impl["methods"][0]["skip_binder"]["id"]]["body"]["Structured"]["body"]
        last = body["statements"][-1]
        for kind in {"Return": None, "Nop": None}, {"Return": None}, {"Nop": 1}, None, 3:
            with self.subTest(kind=kind):
                last["kind"] = kind
                body["statements"] = [last]
                with self.assertRaises(drops.Unverified):
                    code.verify(impl, set())


if __name__ == "__main__":
    unittest.main()
