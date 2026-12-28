#!/usr/bin/env python3
"""How a law is linked to the public library functions of production, for the audit report.

A law's production frontier is what the law and its plumbing reach first outside the lawful
modules: starting from the law, the walk goes through every function defined in a lawful module
(lawful.rs or lawful/) whose role (roles.py) is not an assumption, so the laws, terms and
inputs, the environment's harness and extract, and any other lawful file, and stops at the first
function defined anywhere else. It neither enters nor counts a function of an assumption, the
attacker (laws/attacker.rs, laws/attacker/) or the model (environment/model, the shared
hash model environment.rs): what only the model calls is what the model assumes, not what the
law runs. A public library
function is a function, method or trait method that downstream users of its crate can call: one
that rustdoc documents for the crate, with its default features, so reachable through public
paths from the crate root (re-exports included, `#[doc(hidden)]` items excluded), including the
methods of the trait implementations it documents. A frontier function is matched to rustdoc by
file, name and lines.

A law may also run a model. The table [coverage] of lawful.toml lists:
  refinements  the laws that prove a model function to match a public library function
  models       the other functions of the files that hold a model:
                 unlinked   a model that no law links to production
                 helpers    a part of a model, which does not stand for production on its own
  exceptions   the laws that reach no public library function, each with the reason
Models are found by a walk like the frontier's, which goes through every lawful function and stops
at a model of a public function, as what that model calls is its own business.

The link of a law has up to four parts:
  calls F                     the law runs production's F
  F proved (C)                the law runs a model that the refinement law C proves to match F
  M MODEL ONLY                the law runs the model M, which no law links to production
  no proved link (R)          the law has neither of the first two, for the reason R of the exceptions
"""

import collections
import functools
import os
import re
import sys
import tomllib
from pathlib import Path

# roles.py classifies the files of a lawful module; python3 -I leaves this directory off the path.
# Importing it writes no __pycache__ into the repository.
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from roles import ASSUMPTIONS, is_lawful, role  # noqa: E402

@functools.cache
def crate_of(path):
    """The crate (as rustdoc names it) of the repository file `path`, from its Cargo.toml."""
    for directory in (Path(path).parent, *Path(path).parent.parents):
        manifest = directory / "Cargo.toml"
        if manifest.is_file():
            cfg = tomllib.loads(manifest.read_text())
            if "package" in cfg:
                return cfg.get("lib", {}).get("name", cfg["package"]["name"]).replace("-", "_")
    return None


def type_name(ty, paths):
    """The name of a type as rustdoc gives it, without its module."""
    if isinstance(ty, dict):
        if "resolved_path" in ty:
            resolved = ty["resolved_path"]
            path = paths.get(str(resolved.get("id")), {}).get("path")
            return path[-1] if path else resolved["path"].split("::")[-1]
        if "borrowed_ref" in ty:
            return type_name(ty["borrowed_ref"]["type"], paths)
        if "generic" in ty:
            return ty["generic"]
    return "?"


def public_paths(doc):
    """For each item rustdoc documents, a path from the crate root, through modules and re-exports."""
    index = doc["index"]
    out = {}
    queue = collections.deque([(str(doc["root"]), ())])
    while queue:
        key, path = queue.popleft()
        if key in out or key not in index:
            continue
        out[key] = path
        inner = index[key]["inner"]
        if "module" not in inner:
            continue
        for child in inner["module"]["items"]:
            item = index.get(str(child), {})
            use = item.get("inner", {}).get("use")
            if use is None:
                queue.append((str(child), (*path, item.get("name"))))
            elif use["id"] is not None and use["is_glob"]:
                module = index.get(str(use["id"]), {}).get("inner", {}).get("module", {})
                for grandchild in module.get("items", []):
                    name = index.get(str(grandchild), {}).get("name")
                    queue.append((str(grandchild), (*path, name)))
            elif use["id"] is not None:
                queue.append((str(use["id"]), (*path, use["name"])))
    return out


def strip(path):
    """A Rust path without its generic arguments, as a tuple of segments."""
    depth, out = 0, ""
    for c in path:
        depth += {"<": 1, ">": -1}.get(c, 0)
        if depth == 0 and c != ">":
            out += c
    return tuple(out.strip().split("::"))


class Crate:
    """What downstream users of a crate can call, from its rustdoc JSON."""

    def __init__(self, doc):
        index, paths = doc["index"], doc["paths"]
        reachable = public_paths(doc)
        # Types and traits by their definition paths: those of this crate that rustdoc documents,
        # and every trait of another crate.
        self.types = set()
        self.traits = set()
        for key, entry in paths.items():
            if entry["crate_id"] != 0:
                if entry["kind"] == "trait":
                    self.traits.add(tuple(entry["path"]))
            elif key in index and entry["kind"] in ("struct", "enum", "union"):
                self.types.add(tuple(entry["path"]))
            elif key in index and entry["kind"] == "trait":
                self.traits.add(tuple(entry["path"]))
        owner = {}
        for item in index.values():
            inner = item["inner"]
            if "impl" in inner:
                imp = inner["impl"]
                if imp["is_synthetic"] or imp["blanket_impl"] is not None:
                    continue
                ty = type_name(imp["for"], paths)
                trait = imp["trait"]["path"].split("::")[-1] if imp["trait"] else None
                for child in imp["items"]:
                    owner[str(child)] = (f"<{ty} as {trait}>" if trait else ty, trait)
            elif "trait" in inner:
                for child in inner["trait"]["items"]:
                    owner[str(child)] = (item["name"], None)
        # The functions rustdoc documents, by file: (first line, last line, name, display name).
        self.functions = collections.defaultdict(list)
        for key, item in index.items():
            if item["crate_id"] != 0 or "function" not in item["inner"] or not item.get("span"):
                continue
            if key in owner:
                # No caller can call Drop::drop.
                if owner[key][1] == "Drop":
                    continue
                name = f"{owner[key][0]}::{item['name']}"
            else:
                name = "::".join(reachable.get(key, (item["name"],)))
            span = item["span"]
            self.functions[span["filename"]].append(
                (span["begin"][0], span["end"][0], item["name"], name)
            )

    def find(self, function):
        """The display name of the public function that `function` is, or None."""
        rust, path, lo, hi, _ = function
        # Aeneas writes a method of a trait implementation as a::{impl Trait<..> for Type<..>}::m.
        impl = re.fullmatch(r"(.*)::\{impl (.*)\}::(\w+)", rust)
        name = impl.group(3) if impl else rust.split("::")[-1]
        for begin, end, item, display in self.functions.get(path, []):
            if item == name and begin <= hi and end >= lo:
                return display
        # rustdoc leaves out the implementations of a type defined in a private module even when
        # a public type alias names it, so a method of a trait implementation is also public when
        # rustdoc documents both its type and its trait.
        if impl and name != "drop":
            header, depth = impl.group(2), 0
            for i, c in enumerate(header):
                depth += {"<": 1, ">": -1}.get(c, 0)
                if depth == 0 and header.startswith(" for ", i):
                    trait, ty = strip(header[:i]), strip(header[i + 5 :])
                    if trait in self.traits and ty in self.types:
                        return f"<{'::'.join(ty[-2:])} as {'::'.join(trait[-2:])}>::{name}"
                    break
        return None


def frontier(root, reached):
    """The functions outside the lawful modules that `root` reaches first, through lawful ones
    other than the assumptions (attacker and model)."""
    seen, stack, out = {root}, [root], []
    while stack:
        for callee in reached[stack.pop()][4]:
            if callee in seen:
                continue
            seen.add(callee)
            path = reached[callee][1]
            if path and is_lawful(path):
                if role(path) not in ASSUMPTIONS:
                    stack.append(callee)
            else:
                out.append(reached[callee])
    return out


def models_run(root, reached, known):
    """The names in `known` of the model functions that `root` runs. The walk goes through every
    lawful function, and stops at one that `known` maps to a public function."""
    seen, stack, out = {root}, [root], set()
    while stack:
        for callee in reached[stack.pop()][4]:
            if callee in seen:
                continue
            seen.add(callee)
            path = reached[callee][1]
            if not path or not is_lawful(path):
                continue
            name = "::".join(strip(reached[callee][0]))
            if name in known:
                out.add(name)
                if known[name]:
                    continue
            stack.append(callee)
    return out


def link(direct, proved, unlinked, reason):
    """The text that says how a law is linked to production."""
    parts = []
    if direct:
        parts.append("calls " + ", ".join(f"`{f}`" for f in sorted(direct)))
    if proved:
        parts.append(", ".join(f"`{f}` proved (" + ", ".join(f"`{c}`" for c in sorted(proved[f]))
                               + ")" for f in sorted(proved)))
    if unlinked:
        parts.append(", ".join(f"`{m.split('::')[-1]}`" for m in sorted(unlinked)) + " MODEL ONLY")
    if reason is not None:
        parts.append(f"no proved link ({reason})")
    return "; ".join(parts)


def read_policy(path):
    """What [coverage] of lawful.toml, which cargo-lawful validated, says about laws:
    exceptions   (module, law) -> reason
    refinements  [(module, law, model function, public function)]
    models       (module, model function) -> "-" (no law links it to production) or "helper" """
    with open(path, "rb") as file:
        coverage = tomllib.load(file).get("coverage", {})
    exceptions, models = {}, {}

    def add(out, key, value):
        if key in out:
            sys.exit(f"{path}: {key[1]} of {key[0]} is listed twice")
        out[key] = value

    for entry in coverage.get("exceptions", []):
        for law in entry["laws"]:
            add(exceptions, (entry["module"], law), entry["reason"])
    for entry in coverage.get("models", []):
        for key, stands in (("unlinked", "-"), ("helpers", "helper")):
            for model in entry.get(key, []):
                add(models, (entry["module"], model), stands)
    refinements = [(e["module"], e["law"], e["model"], e["function"])
                   for e in coverage.get("refinements", [])]
    return exceptions, refinements, models
