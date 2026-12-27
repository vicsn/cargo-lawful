"""What cargo lawful derives, on translations of Charon and rustdoc JSON written by hand."""

import importlib.machinery
import importlib.util
import json
from pathlib import Path
import tempfile
import tomllib
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / "cargo-lawful"
loader = importlib.machinery.SourceFileLoader("cargo_lawful_derive", str(SCRIPT))
spec = importlib.util.spec_from_loader("cargo_lawful_derive", loader)
lawful = importlib.util.module_from_spec(spec)
loader.exec_module(lawful)


def meta(name, **more):
    return {"name": [{"Ident": [part, 0]} for part in name.split("::")], **more}


def function(number, *calls, start=False):
    return {"def_id": number, "item_meta": meta(f"demo::f{number}", started_from=start), "body": list(calls)}


def trait(number, name, **methods):
    """A trait, with the function of each provided method, or None for a required one."""
    return {"def_id": number, "item_meta": meta(name), "methods": [
        {"skip_binder": {"name": m, "signature": {}, "default": f if f is None else {"id": f}}}
        for m, f in methods.items()]}


def implementation(number, of, *functions):
    return {"def_id": number, "impl_trait": {"id": of}, "implied_trait_refs": [],
            "methods": [{"skip_binder": {"id": f}} for f in functions]}


def clause(of):
    return {"kind": {"Clause": 0}, "trait_decl_ref": {"id": of}}


def implemented(number, of):
    return {"kind": {"TraitImpl": {"id": number}}, "trait_decl_ref": {"id": of}}


def method(ref, index):
    return {"Trait": [ref, index]}


def crate(functions, traits, implementations=()):
    return {"fun_decls": functions, "trait_decls": traits, "trait_impls": list(implementations),
            "global_decls": []}


class Uncalled(unittest.TestCase):
    def test_a_method_that_only_unreachable_code_calls(self):
        found = lawful.uncalled_methods(crate(
            [function(0, method(clause(0), 0), start=True), function(1, method(clause(0), 1))],
            [trait(0, "demo::T", a=None, b=None)]))
        self.assertEqual(found, {"demo::T": {"b"}})

    def test_a_call_that_charon_resolved(self):
        found = lawful.uncalled_methods(crate(
            [function(0, {"Fun": 2}, start=True), function(2)],
            [trait(0, "demo::T", a=None, b=None)], [implementation(0, 0, 2, 3)]))
        self.assertEqual(found, {"demo::T": {"b"}})

    def test_only_implementations_in_use_run(self):
        """a calls b in the implementation that is not used, and c in the one that is."""
        used = {"skip_binder": implemented(0, 0)}
        found = lawful.uncalled_methods(crate(
            [function(0, method(clause(0), 0), used, start=True),
             function(1, method(clause(0), 2)), function(2, method(clause(0), 1))],
            [trait(0, "demo::T", a=None, b=None, c=None)],
            [implementation(0, 0, 1, 8, 8), implementation(1, 0, 2, 9, 9)]))
        self.assertEqual(found, {"demo::T": {"b"}})

    def test_a_provided_method_runs_where_it_is_not_overridden(self):
        traits = [trait(0, "demo::T", a=1, b=None)]
        functions = [function(0, method(clause(0), 0), {"skip_binder": implemented(0, 0)}, start=True),
                     function(1, method(clause(0), 1)), function(2)]
        inherits, overrides = implementation(0, 0, 1, 3), implementation(0, 0, 2, 3)
        self.assertEqual(lawful.uncalled_methods(crate(functions, traits, [inherits])), {})
        self.assertEqual(lawful.uncalled_methods(crate(functions, traits, [overrides])), {"demo::T": {"b"}})

    def test_interned_references_are_told_from_types_and_spans(self):
        """Number 7 is a trait reference where a method is called, and something else elsewhere."""
        table = [{"Value": [7, implemented(0, 0)]}, {"Value": [7, {"Adt": {"Fun": 3}}]}]
        functions = [function(0, {"span": {"Deduplicated": 7}}, start=True), function(1, table)]
        traits, implementations = [trait(0, "demo::T", a=None)], [implementation(0, 0, 3)]
        self.assertEqual(lawful.uncalled_methods(crate(functions, traits, implementations)),
                         {"demo::T": {"a"}})
        functions[0]["body"].append(method({"Deduplicated": 7}, 0))
        self.assertEqual(lawful.uncalled_methods(crate(functions, traits, implementations)), {})

    def test_drops_are_calls(self):
        found = lawful.uncalled_methods(crate([function(0, start=True)],
                                              [trait(0, "core::ops::drop::Drop", drop=None)]))
        self.assertEqual(found, {})


def documented(traits, claims):
    """Rustdoc JSON of a crate: traits by name, as (parents, methods), a method being whether it has
    a body and returns bool, or None for a trait of another crate; and claims by name, as the traits
    of a parameter."""
    ids = {name: number for number, name in enumerate(traits, 100)}

    def bounds(names):
        return [{"trait_bound": {"trait": {"path": n, "id": ids[n]}}} for n in names]

    def documented_function(name, generics, body=True, output="bool"):
        return {"crate_id": 0, "name": name, "inner": {"function": {
            "generics": generics, "has_body": body, "sig": {"output": {"primitive": output}}}}}

    index, paths = {}, {}
    for name, known in traits.items():
        paths[str(ids[name])] = {"crate_id": 0 if known else 1, "kind": "trait",
                                 "path": ["demo" if known else "other", "model", name]}
        if known:
            parents, methods = known
            for method, (body, output) in methods.items():
                index[name + method] = documented_function(method, {}, body, output)
            index[str(ids[name])] = {"crate_id": 0, "name": name, "inner": {"trait": {
                "bounds": bounds(parents), "items": [name + method for method in methods]}}}

    def module(name, *items):
        index[name] = {"crate_id": 0, "name": name, "inner": {"module": {"items": list(items)}}}

    for name, of in claims.items():
        index["claim " + name] = documented_function(
            name, {"params": [{"name": "T", "kind": {"type": {"bounds": bounds(of)}}}]})
    module("claims", *("claim " + name for name in claims))
    module("formal", "claims")
    module("demo", "formal")
    return {"root": "demo", "index": index, "paths": paths}


class Starts(unittest.TestCase):
    LAWS = {"holds": (True, "bool"), "required": (False, "bool"), "size": (True, "usize")}

    def starts(self, doc):
        with tempfile.TemporaryDirectory() as out:
            path = Path(out) / "cargo/doc/demo.json"
            path.parent.mkdir(parents=True)
            path.write_text(json.dumps(doc))
            claims = lawful.claim_modules(Path(out), {"crate": "demo"})
        entry = dict(crate="demo", impls=[], claims=claims)
        options = lawful.charon_options(dict(charon=[], aeneas=[], features=[]),
                                        dict(name="demo", features=[]), entry, [], [])
        return [o.split("=", 1)[1] for o in options if o.startswith("--start-from=")]

    def test_the_laws_of_an_assumed_trait(self):
        found = self.starts(documented({"AssumedFamily": ([], self.LAWS), "AssumedOther": ([], self.LAWS),
                                        "Plain": ([], self.LAWS)},
                                       {"claim": ["AssumedFamily", "Plain"]}))
        self.assertEqual(found, ["demo::formal::claims", "demo::model::AssumedFamily::holds"])

    def test_a_parent_that_is_assumed(self):
        found = self.starts(documented({"AssumedFamily": ([], self.LAWS), "Child": (["AssumedFamily"], {})},
                                       {"claim": ["Child"]}))
        self.assertEqual(found, ["demo::formal::claims", "demo::model::AssumedFamily::holds"])

    def test_a_trait_of_another_crate(self):
        doc = documented({"AssumedFamily": None}, {"claim": ["AssumedFamily"]})
        functions = [i for i in doc["index"].values() if "function" in i["inner"]]
        self.assertEqual(lawful.assumed_traits(doc, functions), {"other::model::AssumedFamily": None})
        entry = dict(crate="demo", impls=[], claims=[
            dict(module="demo::formal::claims", assumes={"other::model::AssumedFamily": ["holds"]})])
        self.assertEqual(lawful.law_includes(entry), ["--include=other::model::*"])


class DependencyFeatures(unittest.TestCase):
    PACKAGE = '[[package]]\nname = "{}"\nversion = "{}"\n'
    REGISTRY = 'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
    CFG = dict(charon=[], aeneas=[], features=["std", "tracing/max_level_off", "log/max_level_off"])

    def workspace(self, directory, *locked):
        root = Path(directory).resolve()
        (root / "demo/src").mkdir(parents=True)
        (root / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = [\n  "demo",\n]\n')
        (root / "Cargo.lock").write_text("version = 4\n\n" + "\n".join(
            self.PACKAGE.format(name, version) + (self.REGISTRY if name != "demo" else "")
            for name, version in locked))
        return root, root / "target/lawful"

    def test_the_view_of_the_workspace(self):
        with tempfile.TemporaryDirectory() as directory:
            root, out = self.workspace(directory, ("demo", "0.1.0"), ("log", "0.4.33"), ("tracing", "0.1.44"))
            for _ in range(2):
                view = lawful.extraction_root(root, out, self.CFG)
            self.assertEqual((view / "demo").resolve(), root / "demo")
            read = lambda path: tomllib.loads((view / path).read_text())
            self.assertEqual(read("Cargo.toml")["workspace"],
                             dict(resolver="2", members=["lawful-features", "demo"]))
            self.assertEqual({name: d["features"] for name, d in read("lawful-features/Cargo.toml")["dependencies"].items()},
                             dict(tracing=["max_level_off"], log=["max_level_off"]))
            [demo, added, *others] = read("Cargo.lock")["package"]
            self.assertEqual(added, dict(name="lawful-features", version="0.0.0", dependencies=["log", "tracing"]))
            self.assertEqual([demo, *others], tomllib.loads((root / "Cargo.lock").read_text())["package"])

    def test_only_with_features_of_dependencies(self):
        cfg = dict(self.CFG, features=["std"])
        self.assertEqual(lawful.extraction_root(Path("root"), Path("out"), cfg), Path("root"))
        entry = dict(crate="demo", impls=[], claims=[])
        package = dict(name="demo", features=["std"])
        self.assertEqual(lawful.charon_options(cfg, package, entry, [], []),
                         ["--", "--locked", "--lib", "-p", "demo", "--features", "std"])
        self.assertEqual(lawful.charon_options(self.CFG, package, entry, [], []),
                         ["--fold-constant-branches", "--", "--locked", "--lib", "-p", "demo",
                          "-p", "lawful-features", "--features", "std"])

    def test_a_dependency_without_one_locked_version(self):
        for versions in [], ["0.3.0", "0.4.33"]:
            with self.subTest(versions), tempfile.TemporaryDirectory() as directory:
                root, out = self.workspace(directory, ("tracing", "0.1.44"), *(("log", v) for v in versions))
                with self.assertRaisesRegex(ValueError, "features of log need exactly one version"):
                    lawful.extraction_root(root, out, self.CFG)


class Config(unittest.TestCase):
    def test_assumptions_about_drops_are_not_accepted(self):
        for option in '"-assume-pure-drop", "demo::T"', '"--assume-pure-drop", "demo::T"', '"-ignore-drop-code"':
            for table in ["", "[package.demo]\n", '[package.demo.part.tree]\nclaims = ["a"]\n']:
                with self.subTest(option + table), tempfile.TemporaryDirectory() as root:
                    (Path(root) / "lawful.toml").write_text(
                        f'version = "{lawful.VERSION}"\n{table}aeneas = [{option}]\n')
                    with self.assertRaisesRegex(ValueError, "remove -"):
                        lawful.config(Path(root))

    def test_a_feature_of_a_dependency_belongs_to_a_package(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "lawful.toml"
            path.write_text(f'version = "{lawful.VERSION}"\n[package.demo]\nfeatures = ["log/max_level_off"]\n')
            lawful.config(Path(root))
            path.write_text(f'version = "{lawful.VERSION}"\nfeatures = ["log/max_level_off"]\n')
            with self.assertRaisesRegex(ValueError, r"set it in \[package"):
                lawful.config(Path(root))

    def test_derived_options_are_not_accepted(self):
        for option in ("--exclude=demo::T::a", "--start-from=demo::f", "--start-from-pub"):
            for table in ["", "[package.demo]\n", '[package.demo.part.tree]\nclaims = ["a"]\n']:
                with self.subTest(option + table), tempfile.TemporaryDirectory() as root:
                    (Path(root) / "lawful.toml").write_text(
                        f'version = "{lawful.VERSION}"\n{table}charon = ["{option}"]\n')
                    with self.assertRaisesRegex(ValueError, "remove " + option):
                        lawful.config(Path(root))


if __name__ == "__main__":
    unittest.main()
