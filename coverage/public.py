#!/usr/bin/env python3
"""Report how every formal claim is linked to the public library functions of production.

Inputs:
  --claims       TARGET=TSV pairs: the #claim_coverage output of the claims module TARGET, which lists
                 every extracted function each claim reaches and the functions each of them calls
  --rustdoc      rustdoc JSON of each crate of the repository whose functions a claim may call
  --exceptions   the claims allowed to call no public library function
  --refinements  optional proven refinement bridges linking a formal model function to a public
                 library function
  --models       optional: the other functions of the files that hold a model, and what they stand for

A claim's production frontier is what the claim and its plumbing reach first outside the formal
modules: starting from the claim, the walk goes through every function defined in a formal module
(formal.rs or formal/) whose role (trusted.py) is not an assumption, so the claims, terms and
inputs, the environment's harness and extract, and any other formal file, and stops at the first
function defined anywhere else. It neither enters nor counts a function of an assumption, the
attacker (claims/attacker.rs, claims/attacker/) or the model (environment/model, the shared
hash model environment.rs): what only the model calls is what the model assumes, not what the
claim runs. A public library
function is a function, method or trait method that downstream users of its crate can call: one
that rustdoc documents for the crate, with its default features, so reachable through public
paths from the crate root (re-exports included, `#[doc(hidden)]` items excluded), including the
methods of the trait implementations it documents. A frontier function is matched to rustdoc by
file, name and lines.

A claim passes if its frontier holds a public library function (directly or through a proved
refinement bridge in --refinements). A claim that does not is an error unless the exceptions file
lists it. A listed exception that passes or does not exist is an error too.

A claim may also run a model of a public function that no claim proves to match it. Each line of the
models file names such a function of a formal module and what it stands for:
  a public library function   only tests compare the two
  -                           the model stands for no public function
  helper                      it is part of a model, and does not stand for production on its own
Models are found by a walk like the frontier's, which goes through every formal function and stops
at a model of a public function, as what that model calls is its own business. A model file is one
that holds a function of the refinements, or one that the models file links. Every function of a
model file that formal code of another file calls has to be in one of the two lists, so that a new
model cannot go unnoticed. The script cannot tell whether a test compares the two: a reviewer has to.

With --write, the script writes a generated `/// Link to production: ...` line into each claim's
doc comment (immediately before `/// Depends ...`, matching trusted.py). With --check, it fails
if any such line is missing or stale. The line has up to four parts:
  calls F                     the claim runs production's F
  F proved (C)                the claim runs a model that the refinement claim C proves to match F
  F TESTED ONLY               the claim runs a model that only tests compare with F
  M MODEL ONLY                the claim runs the model M, which stands for no public function

The script prints the same for every claim, and writes it as TSV with --tsv.
"""

import argparse
import collections
import functools
import json
import os
import re
import sys
import tomllib
from pathlib import Path

# trusted.py classifies the files of a formal module; python3 -I leaves this directory off the path.
# Importing it writes no __pycache__ into the repository.
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trusted import GROUPS, MARKER as DEPENDS_MARKER, ROOT, is_formal, repo_path, role  # noqa: E402

# The roles whose functions the walk to the frontier neither enters nor counts.
ASSUMPTIONS = GROUPS["assumptions"]
# The second alternative is the line of the versions before 0.19.0, which --write replaces.
LINK_MARKER = re.compile(r"^(\s*)/// (Link to production|Public entrypoint):")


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


def read_claims(pairs):
    """For each (target, claim): its file, its Lean name and, by Lean name, what it reaches."""
    claims = {}
    for pair in pairs:
        target, tsv = pair.split("=", 1)
        for row in open(tsv):
            fields = row.rstrip("\n").split("\t")
            if len(fields) != 7:
                continue
            claim, lean, rust, file, lo, hi, calls = fields
            path = repo_path(target, file)
            # #claim_coverage prints each claim before what it reaches.
            if rust.endswith(f"::claims::{claim}") and path and is_formal(path):
                if (target, claim) in claims:
                    sys.exit(f"{tsv}: {claim} appears twice")
                claims[(target, claim)] = (path, lean, {})
            if (target, claim) not in claims:
                sys.exit(f"{tsv}: a row of {claim} precedes the claim's own row")
            claims[(target, claim)][2][lean] = (rust, path, int(lo), int(hi), calls.split())
    return claims


def frontier(root, reached):
    """The functions outside the formal modules that `root` reaches first, through formal ones
    other than the assumptions (attacker and model)."""
    seen, stack, out = {root}, [root], []
    while stack:
        for callee in reached[stack.pop()][4]:
            if callee in seen:
                continue
            seen.add(callee)
            path = reached[callee][1]
            if path and is_formal(path):
                if role(path) not in ASSUMPTIONS:
                    stack.append(callee)
            else:
                out.append(reached[callee])
    return out


def models_run(root, reached, known):
    """The names in `known` of the model functions that `root` runs. The walk goes through every
    formal function, and stops at one that `known` maps to a public function."""
    seen, stack, out = {root}, [root], set()
    while stack:
        for callee in reached[stack.pop()][4]:
            if callee in seen:
                continue
            seen.add(callee)
            path = reached[callee][1]
            if not path or not is_formal(path):
                continue
            name = "::".join(strip(reached[callee][0]))
            if name in known:
                out.add(name)
                if known[name]:
                    continue
            stack.append(callee)
    return out


def undeclared(reached, files, declared):
    """The functions of the model files `files` that formal code of another file calls and that are
    not in `declared`. Types, constants and trait implementations stand for no function."""
    out = set()
    for _, path, _, _, calls in reached.values():
        if not path or not is_formal(path):
            continue
        for callee in calls:
            rust, file = reached[callee][:2]
            name = "::".join(strip(rust))
            if (file in files and file != path and "{impl" not in rust
                    and not name.split("::")[-1][:1].isupper() and name not in declared):
                out.add(name)
    return out


def link(direct, proved, tested, unlinked, reason):
    """The text that says how a claim is linked to production."""
    parts = []
    if direct:
        parts.append("calls " + ", ".join(f"`{f}`" for f in sorted(direct)))
    if proved:
        parts.append(", ".join(f"`{f}` proved (" + ", ".join(f"`{c}`" for c in sorted(proved[f]))
                               + ")" for f in sorted(proved)))
    if tested:
        parts.append(", ".join(f"`{f}`" for f in sorted(tested)) + " TESTED ONLY")
    if unlinked:
        parts.append(", ".join(f"`{m.split('::')[-1]}`" for m in sorted(unlinked)) + " MODEL ONLY")
    if reason is not None:
        parts.append(f"no proved link ({reason})")
    return "; ".join(parts)


def update(path, claim, text_of_link, write):
    """Set the claim's `/// Link to production:` doc line; returns whether it already matched."""
    full = os.path.join(ROOT, path)
    text = open(full).readlines()
    sig = re.compile(rf"^\s*(pub(\([^)]*\))?\s+)?fn {re.escape(claim)}\b")
    starts = [i for i, line in enumerate(text) if sig.match(line)]
    if len(starts) != 1:
        sys.exit(f"{path}: expected one definition of {claim}, found {len(starts)}")
    fn_i = starts[0]
    end = fn_i
    while end > 0 and text[end - 1].lstrip().startswith("#["):
        end -= 1
    start = end
    while start > 0 and text[start - 1].lstrip().startswith("///"):
        start -= 1
    if start == end:
        sys.exit(f"{path}: {claim} has no doc comment")
    indent = re.match(r"^\s*", text[end - 1]).group(0)
    line = f"{indent}/// Link to production: {text_of_link}.\n"
    # Place before `/// Depends ...` if present, otherwise at the end of the doc comment.
    insert_at = end - 1 if DEPENDS_MARKER.match(text[end - 1]) else end
    existing = [i for i in range(start, insert_at) if LINK_MARKER.match(text[i])]
    if existing:
        ep_start = existing[0]
        if ep_start == insert_at - 1 and text[ep_start] == line:
            return True
        text[ep_start:insert_at] = [line]
    else:
        text.insert(insert_at, line)
    if write:
        open(full, "w").writelines(text)
    return False


def read_exceptions(path):
    """(target, claim) -> reason, from the lines `target claim reason`."""
    out = {}
    for number, line in enumerate(open(path), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 2)
        if len(parts) != 3:
            sys.exit(f"{path}:{number}: expected 'target claim reason'")
        if (parts[0], parts[1]) in out:
            sys.exit(f"{path}:{number}: {parts[0]} {parts[1]} is listed twice")
        out[(parts[0], parts[1])] = parts[2]
    return out


def read_refinements(path):
    """List of (target, ref_claim, model_fn, pub_display) from `target claim model public`."""
    out = []
    if not path:
        return out
    for number, line in enumerate(open(path), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 3)
        if len(parts) != 4:
            sys.exit(f"{path}:{number}: expected 'target refinement_claim model_function public_function'")
        out.append(tuple(parts))
    return out


def read_models(path):
    """(target, model function) -> what it stands for, from the lines `target model public|-|helper`."""
    out = {}
    if not path:
        return out
    for number, line in enumerate(open(path), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 2)
        if len(parts) != 3:
            sys.exit(f"{path}:{number}: expected 'target model_function public_function|-|helper'")
        if (parts[0], parts[1]) in out:
            sys.exit(f"{path}:{number}: {parts[1]} is listed twice")
        out[(parts[0], parts[1])] = parts[2]
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--claims", nargs="+", required=True, metavar="TARGET=TSV")
    parser.add_argument("--rustdoc", nargs="+", required=True, metavar="JSON")
    parser.add_argument("--exceptions")
    parser.add_argument("--partial", action="store_true")
    parser.add_argument("--refinements", help="proven refinement bridges linking model functions to public functions")
    parser.add_argument("--models", help="the model functions that no refinement links, and what they stand for")
    parser.add_argument("--tsv", help="write each claim's link to production here")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="update each claim's Link to production doc line")
    mode.add_argument("--check", action="store_true", help="fail if any claim's Link to production doc line is stale")
    args = parser.parse_args()

    public = {}
    for path in args.rustdoc:
        doc = json.load(open(path))
        public[doc["index"][str(doc["root"])]["name"]] = Crate(doc)
    claims = read_claims(args.claims)
    exceptions = read_exceptions(args.exceptions) if args.exceptions else {}
    refinements = read_refinements(args.refinements)
    models = read_models(args.models)
    if args.partial:
        modules = {pair.split("=", 1)[0] for pair in args.claims}
        exceptions = {key: reason for key, reason in exceptions.items() if key[0] in modules}
        refinements = [row for row in refinements if row[0] in modules]
        models = {key: stands for key, stands in models.items() if key[0] in modules}
    errors, rows = [], []

    direct_public = {}
    for (target, claim), (path, root, reached) in sorted(claims.items()):
        found = set()
        for function in frontier(root, reached):
            file = function[1]
            if file is None:
                continue
            crate = crate_of(file)
            if crate not in public:
                errors.append(f"{target} {claim}: calls {function[0]} of {file}, whose crate "
                              f"{crate} has no rustdoc (add the package to coverage.packages)")
                continue
            display = public[crate].find(function)
            if display:
                found.add(display)
        direct_public[(target, claim)] = found

    bridges = collections.defaultdict(lambda: collections.defaultdict(list))
    for target, ref_claim, model_fn, pub_display in refinements:
        if (target, ref_claim) not in claims:
            errors.append(f"{target} {ref_claim}: listed as a refinement bridge, but there is no such claim")
            continue
        if pub_display not in direct_public[(target, ref_claim)]:
            errors.append(f"{target} {ref_claim}: refinement bridge claims {pub_display}, "
                          f"but frontier calls {sorted(direct_public[(target, ref_claim)])}")
            continue
        reached_rust = {"::".join(strip(f[0])) for f in claims[(target, ref_claim)][2].values()}
        if model_fn not in reached_rust:
            errors.append(f"{target} {ref_claim}: refinement bridge names {model_fn}, "
                          "which the claim does not reach")
            continue
        bridges[target][model_fn].append((pub_display, ref_claim))

    displays = {name for crate in public.values() for fns in crate.functions.values()
                for *_, name in fns}
    targets = {target for target, _ in claims}
    for target in sorted({target for target, _ in models} - targets):
        errors.append(f"{target}: the models file names it, but it has no claims")
    known, files = {}, {}
    for target in targets:
        listed = {model: stands for (module, model), stands in models.items() if module == target}
        both = sorted(set(listed) & set(bridges[target]))
        errors.extend(f"{target}: {model} is both a refinement bridge and in the models file" for model in both)
        for model, stands in sorted(listed.items()):
            if stands not in ("-", "helper") and stands not in displays:
                errors.append(f"{target}: {model} stands for {stands}, which is no public library function")
        # What each model function stands for: True for a public function.
        known[target] = {model: True for model in bridges[target]}
        known[target].update({model: stands != "-" for model, stands in listed.items() if stands != "helper"})
        paths = collections.defaultdict(set)
        for (module, _), (_, _, reached) in claims.items():
            if module == target:
                for rust, path, *_ in reached.values():
                    paths["::".join(strip(rust))].add(path)
        errors.extend(f"{target}: the models file lists {model}, which no claim reaches"
                      for model in sorted(set(listed) - set(paths)))
        files[target] = {path for model in known[target] for path in paths.get(model, ()) if path}
        declared, missing = set(bridges[target]) | set(listed), set()
        for (module, _), (_, _, reached) in claims.items():
            if module == target:
                missing |= undeclared(reached, files[target], declared)
        errors.extend(f"{target}: claims run {model} of a model file, which neither the refinements nor "
                      "the models file lists" for model in sorted(missing))

    print("How each claim is linked to the public library functions of production.")
    kinds = collections.Counter()
    for (target, claim), (path, root, reached) in sorted(claims.items()):
        direct = direct_public[(target, claim)]
        proved, tested, unlinked = collections.defaultdict(set), set(), set()
        for model in models_run(root, reached, known[target]):
            if model in bridges[target]:
                for pub_display, ref_claim in bridges[target][model]:
                    # A claim that calls the function itself needs no refinement to reach it.
                    if pub_display not in direct:
                        proved[pub_display].add(ref_claim)
            elif known[target][model]:
                tested.add(models[(target, model)])
            else:
                unlinked.add(model)
        reason = exceptions.get((target, claim))
        kinds["call" if direct else "proved" if proved else "none"] += 1
        kinds["tested"] += bool(tested)
        result = link(direct, proved, tested, unlinked, reason)
        if direct or proved:
            if reason is not None:
                errors.append(f"{target} {claim}: listed as an exception, but {result}")
        elif reason is None:
            errors.append(f"{target} {claim}: neither calls a public library function nor runs a model "
                          "proved to match one; frontier: "
                          + ", ".join(sorted(f[0] for f in frontier(root, reached))))
        if (args.write or args.check) and result:
            if not update(path, claim, result, args.write):
                if args.check:
                    errors.append(f"{target} {claim}: stale Link to production doc line in {path} (run cargo lawful coverage --write)")
        rows.append((target, claim, result or "NONE"))
        print(f"{target:<13} {claim:<42} {result or 'NONE'}")
    for target, claim in sorted(set(exceptions) - set(claims)):
        errors.append(f"{target} {claim}: listed as an exception, but there is no such claim")
    if args.tsv:
        with open(args.tsv, "w") as out:
            for row in rows:
                out.write("\t".join(row) + "\n")
    print(f"{len(rows)} claims: {kinds['call']} call a public library function, {kinds['proved']} run "
          f"only models of which one is proved to match one, {kinds['none']} do neither; {kinds['tested']} run a "
          "model that is only tested")
    for error in errors:
        print(f"error: {error}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
