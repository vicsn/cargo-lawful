"""End-to-end tests of proof libraries: a package whose proofs reuse another package's extraction
and proved lemmas (proofs-from).

tests/library is a workspace with a kernel library, which states claims about a counter and proves
a lemma about `kernel::bump` in its proof library (proofs/Kernel/Bump.lean), and a protocol
library built on the kernel, whose lawful.toml table says proofs-from = ["kernel"]. The protocol's
extraction names the kernel's Lean definitions instead of extracting them again, so its proof of
`advance_within` applies the kernel's lemma. Each test runs `cargo lawful` on a copy of that
workspace and needs the tools of tests/test_aeneas.py.

Run with: python3 -m unittest discover -s tests -p test_library.py -v
"""

import importlib.machinery
import importlib.util
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from test_aeneas import lawful, workspace_of

FIXTURE = "library"
SCRIPT = Path(__file__).resolve().parent.parent / "cargo-lawful"
loader = importlib.machinery.SourceFileLoader("cargo_lawful", str(SCRIPT))
spec = importlib.util.spec_from_loader("cargo_lawful", loader)
cargo_lawful = importlib.util.module_from_spec(spec)
loader.exec_module(cargo_lawful)


def configure(text):
    with tempfile.TemporaryDirectory() as root:
        (Path(root) / "lawful.toml").write_text(
            f'version = "{cargo_lawful.VERSION}"\nrelease = "r"\n' + text)
        return cargo_lawful.config(Path(root))


class Configuration(unittest.TestCase):
    """proofs-from in lawful.toml, without the tools."""

    def test_libraries_come_first(self):
        cfg = configure('[package.b]\nproofs-from = ["a"]\n[package.c]\nproofs-from = ["b"]\n')
        self.assertEqual(cargo_lawful.with_libraries(cfg, ["c"]), ["a", "b", "c"])
        self.assertEqual(cargo_lawful.with_libraries(cfg, ["a"]), ["a"])

    def test_rejects_a_cycle(self):
        cfg = configure('[package.a]\nproofs-from = ["b"]\n[package.b]\nproofs-from = ["a"]\n')
        with self.assertRaises(ValueError):
            cargo_lawful.with_libraries(cfg, ["a"])

    def test_must_be_a_list_of_packages(self):
        with self.assertRaises(ValueError):
            configure('[package.b]\nproofs-from = "a"\n')


class ProofLibraries(unittest.TestCase):
    def test_reuses_the_extraction_and_the_lemmas_of_the_library(self):
        with workspace_of(FIXTURE) as root:
            out = root / "target/lawful"
            # Selecting the protocol extracts and proves the kernel too, before it.
            result = lawful(root, "check", "-p", "protocol")
            self.assertEqual(result.returncode, 0, result.stderr)
            for claim in ("kernel::formal::claims::bump_within",
                          "kernel::formal::claims::idle_stays",
                          "kernel::formal::claims::side_at_limit",
                          "protocol::formal::claims::advance_within",
                          "protocol::formal::claims::halt_halts",
                          "protocol::formal::claims::open_below"):
                self.assertIn(f"Proved claim {claim}", result.stderr)
            self.assertLess(result.stderr.index("Extracted kernel"),
                            result.stderr.index("Extracted protocol"))
            # The protocol's extraction imports the kernel's and calls its definitions, and
            # declares none of the kernel's items itself.
            generated = out / "gen/protocol"
            types, funs = ((generated / f"{m}.lean").read_text() for m in ("Types", "Funs"))
            self.assertIn("import Kernel.Gen.Funs", types)
            self.assertIn("kernel.bump c", funs)
            self.assertIn("| kernel.Side.Below =>", funs)
            # The protocol implements the kernel's traits, with their parent clause, constant
            # and default method, and runs the kernel's generic function with that.
            self.assertIn("def Halt.Insts.KernelMachine : kernel.Machine Halt", funs)
            self.assertIn("NamedInst := Halt.Insts.KernelNamed", funs)
            self.assertIn("first := kernel.Machine.first.default Halt.Insts.KernelMachine", funs)
            self.assertIn("kernel.twice Halt.Insts.KernelMachine", funs)
            self.assertEqual(re.findall(r"^\S*(?:def|opaque|structure|inductive|axiom) kernel\.",
                                        types + funs, re.M), [])
            self.assertFalse((generated / "FunsExternal.lean").exists())

    def test_without_the_library_the_kernel_is_extracted_twice(self):
        with workspace_of(FIXTURE) as root:
            config = root / "lawful.toml"
            config.write_text(re.sub(r"(?s)\[package\.protocol\].*", "", config.read_text()))
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            # The protocol's extraction declares the kernel's items again, which clash with the
            # kernel's own that its lemma is about.
            result = lawful(root, "check")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Failed claim protocol::formal::claims::advance_within", result.stderr)
            self.assertIn("environment already contains", result.stderr)

    def test_requires_a_dependency(self):
        with workspace_of(FIXTURE) as root:
            config = root / "lawful.toml"
            config.write_text(config.read_text() + '[package.kernel]\nproofs-from = ["protocol"]\n')
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "track-claims")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("proofs-from protocol, which kernel does not depend on", result.stderr)

    def test_requires_the_features_of_the_library(self):
        with workspace_of(FIXTURE) as root:
            # The kernel's extraction enables its feature formal, which the protocol's build of
            # the kernel does not: their kernels could differ.
            manifest = root / "kernel/Cargo.toml"
            manifest.write_text(manifest.read_text() + "\n[features]\nformal = []\n")
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True,
                           capture_output=True)
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            result = lawful(root, "check", "-p", "protocol")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("protocol compiles kernel with the features [()]", result.stderr)


if __name__ == "__main__":
    unittest.main()
