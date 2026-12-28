"""Discovery with rustdoc JSON: the lawful implementations, the contracts and the laws of a package."""

import json
import os
from pathlib import Path
import re

from .config import capped_rustflags, LAWS_MODULE, package_cfg, packages, rustflags
from .term import attempt, Failure, Progress, quietly, run, show_failure, status

def render(ty, paths):
    """A type of rustdoc JSON as Rust writes it, with the full path of each named type."""
    if not isinstance(ty, dict):
        return "_"
    if "resolved_path" in ty:
        p = ty["resolved_path"]
        known = paths.get(str(p["id"]))
        return "::".join(known["path"]) if known else p["path"]
    if "primitive" in ty:
        return ty["primitive"]
    if "generic" in ty:
        return ty["generic"]
    if "tuple" in ty:
        return "(" + ", ".join(render(t, paths) for t in ty["tuple"]) + ")"
    return "_"


def names_lawful_code(package, laws_module):
    """Whether the sources of a package name a Lawful* trait, a contract (a function contract_*
    returning bool) or every module on the path of the modules of laws: one that names none
    holds no implementation, no contract and no law that it wrote itself."""
    wanted = [re.compile(rb"\bLawful\w"), re.compile(rb"\bfn\s+contract_\w+[^{;]*->\s*bool\b")]
    modules = [re.compile(rb"\bmod\s+" + re.escape(name.encode()) + rb"\b")
               for name in laws_module.split("::")]
    declared = set()
    for path in Path(package["src"]).parent.rglob("*.rs"):
        data = path.read_bytes()
        if any(pattern.search(data) for pattern in wanted):
            return True
        declared |= {i for i, pattern in enumerate(modules) if pattern.search(data)}
    return len(declared) == len(modules)


def rustdoc_json(root, target, selection, bootstrap, private, options=(), progress=None,
                 span=(0.0, 1.0)):
    """Have cargo doc write the rustdoc JSON of the packages selection into the Cargo target
    directory target (in its doc/). With private, the documentation is of every item and with
    cfg(lawful): what the laws are tracked in. Otherwise it is what the users of a crate see.
    RUSTC_BOOTSTRAP, which the JSON needs, is bootstrap: the crates it is scoped to, or "1".
    Returns the exit status and the output."""
    flags = " -Z unstable-options --output-format json --cap-lints warn"
    env = dict(RUSTC_BOOTSTRAP=bootstrap)
    if private:
        env.update(RUSTDOCFLAGS=rustflags("RUSTDOCFLAGS") + flags + " --document-private-items",
                   RUSTFLAGS=capped_rustflags())
    else:
        env.update(RUSTDOCFLAGS=os.environ.get("RUSTDOCFLAGS", "") + flags)
    return attempt(root, "cargo", "doc", "--locked", "--lib", "--no-deps", *options,
                   *[arg for name in selection for arg in ("-p", name)], "--target-dir", target,
                   progress=progress, span=span, **env)


def public_docs(root, target, libs):
    """The public rustdoc JSON of the workspace libraries libs, by crate."""
    code, output = rustdoc_json(root, target, [p["name"] for p in libs],
                                ",".join(p["crate"] for p in libs), private=False)
    if code:
        raise Failure(f"cargo doc failed with exit status {code}", output)
    return {p["crate"]: target / "doc" / f"{p['crate']}.json" for p in libs}


def reached_libs(root, metadata, cfg, entries, crates):
    """The workspace libraries whose public documentation says how laws are linked to production:
    those of entries, those of coverage.packages, and those among the crates that the laws reach,
    so that a law which calls into another crate needs no entry in coverage.packages."""
    names = [e["cargo"] for e in entries] + cfg.get("coverage", {}).get("packages", [])
    workspace = {p["crate"]: p["name"] for p in packages(root, metadata, None)}
    names.extend(workspace[c] for c in sorted(crates) if c in workspace)
    return packages(root, metadata, sorted(set(names)))


def document(root, out, cfg, chosen, verb="Laws tracked", laws_module=None):
    """Private rustdoc JSON of every chosen package, with cfg(lawful), in one Cargo invocation per
    set of features. Returns the packages that are documented: all of them, or with laws_module
    (the whole workspace, when no package is selected) all but those that do not compile with
    cfg(lawful) and name no lawful code, each of which it reports. A workspace need not keep the
    crates that it proves nothing of compiling with that cfg."""
    progress = Progress("Documenting")
    written = {p["name"]: out / "cargo/doc" / f"{p['crate']}.json" for p in chosen}
    for path in written.values():
        path.unlink(missing_ok=True)
    # One run per set of features: Cargo ignores <package>/<feature> for a selected member of a
    # virtual workspace, so each run selects the packages that enable exactly the same features.
    # The lints of the documentation, which a workspace may deny, do not stop the discovery.
    groups = {}
    for p in chosen:
        enabled = tuple(f for f in package_cfg(cfg, p["name"])["features"] if f in p["features"])
        groups.setdefault(enabled, []).append(p)
    failed = None
    for done, (enabled, group) in enumerate(groups.items()):
        # With laws_module, a package that does not compile is ours to report (below).
        with quietly(bool(laws_module)):
            code, output = rustdoc_json(
                root, out / "cargo", [p["name"] for p in group], ",".join(p["crate"] for p in group),
                private=True, progress=progress, span=(done / len(groups), (done + 1) / len(groups)),
                options=[*(["--keep-going"] if laws_module else []),
                         *(["--features", ",".join(enabled)] if enabled else [])])
        if code and not laws_module:
            raise Failure(f"cargo doc failed with exit status {code}", output)
        failed = failed or (code and output)
    progress.clear()
    missing = [p for p in chosen if not written[p["name"]].exists()]
    if missing:
        lawful = [p["name"] for p in missing if names_lawful_code(p, laws_module)]
        if lawful or len(missing) == len(chosen):
            show_failure(failed or "")
            raise ValueError("cargo doc failed with cfg(lawful) on " + ", ".join(
                lawful or [p["name"] for p in missing]))
        status("Skipped", f"{', '.join(p['name'] for p in missing)}: without a Lawful trait, a contract "
               "or a module of laws in the sources, and not compiling with cfg(lawful): the log says "
               "why. Select one with -p to require it", "1;33")
        chosen = [p for p in chosen if p not in missing]
    names = [p["name"] for p in chosen]
    if verb:
        status(verb, ", ".join(names) if len(names) <= 3 else f"{len(names)} packages")
    return chosen


def trait_laws(doc, trait_id):
    """The provided methods of a trait documented in doc that return bool, in declaration order.
    None when the trait is defined in another crate, whose items doc does not hold."""
    trait = doc["index"].get(str(trait_id))
    if not trait:
        return None
    names = []
    for item_id in trait["inner"]["trait"]["items"]:
        item = doc["index"].get(str(item_id), {})
        function = (item.get("inner") or {}).get("function")
        if function and function.get("has_body") \
                and function["sig"].get("output") == {"primitive": "bool"}:
            names.append(item["name"])
    return names


def assumed_traits(doc, functions):
    """The traits named Assumed* that functions documented in doc are generic over, directly or as a
    parent of such a trait: their paths, with their trait laws, which are what a law over them assumes.
    The trait laws are None for a trait of another crate, whose items doc does not hold."""
    found, seen = {}, set()
    nodes = [f["inner"]["function"]["generics"] for f in functions]
    while nodes:
        node = nodes.pop()
        if isinstance(node, list):
            nodes.extend(node)
        if not isinstance(node, dict):
            continue
        nodes.extend(node.values())
        trait_id = ((node.get("trait_bound") or {}).get("trait") or {}).get("id")
        if trait_id is None or trait_id in seen:
            continue
        seen.add(trait_id)
        trait = doc["index"].get(str(trait_id))
        if trait and "trait" in trait["inner"]:
            nodes.append(trait["inner"]["trait"]["bounds"])
        known = doc["paths"].get(str(trait_id))
        if known and known["path"][-1].startswith("Assumed"):
            found["::".join(known["path"])] = trait_laws(doc, trait_id)
    return dict(sorted(found.items()))


def assume_elsewhere(root, out, cfg, metadata, entries):
    """Find the trait laws of the assumed traits that the laws of entries take from other packages of
    the workspace."""
    missing = {trait for entry in entries for module in entry["laws"]
               for trait, found in module["assumes"].items() if found is None}
    if not missing:
        return
    owners = {p["crate"]: p for p in packages(root, metadata, None)}
    if unknown := sorted(t for t in missing if t.split("::")[0] not in owners):
        raise ValueError(f"laws assume {', '.join(unknown)}: an Assumed trait must be one of the "
                         "workspace, for its trait laws to be extracted")
    chosen = [owners[crate] for crate in sorted({t.split("::")[0] for t in missing})]
    document_packages(root, out, cfg, {p["name"]: p["features"] for p in chosen})
    known = {}
    for package in chosen:
        doc = json.loads((out / "cargo/doc" / f"{package['crate']}.json").read_bytes())
        known.update({"::".join(p["path"]): trait_laws(doc, i) for i, p in doc["paths"].items()
                      if p["crate_id"] == 0 and p["kind"] == "trait"})
    for entry in entries:
        for module in entry["laws"]:
            module["assumes"].update({t: known[t] for t in module["assumes"] if t in missing})


def discover(out, package):
    """The local, non-blanket implementations of Lawful* traits, resolved by the compiler."""
    doc = json.loads((out / "cargo/doc" / f"{package['crate']}.json").read_bytes())
    found = []
    for item in doc["index"].values():
        impl = (item.get("inner") or {}).get("impl")
        if item["crate_id"] or not impl or not impl.get("trait") or impl.get("blanket_impl") \
                or impl.get("is_synthetic"):
            continue
        known = doc["paths"].get(str(impl["trait"]["id"]))
        trait = "::".join(known["path"]) if known else impl["trait"]["path"]
        if not trait.split("::")[-1].startswith("Lawful"):
            continue
        overrides = [doc["index"][str(i)]["name"] for i in impl["items"]
                     if str(i) in doc["index"]]
        found.append(dict(trait=trait, implementation=render(impl["for"], doc["paths"]),
                          span=item["span"], overrides=sorted(overrides),
                          provided=sorted(impl.get("provided_trait_methods", [])),
                          trait_laws=trait_laws(doc, impl["trait"]["id"])))
    return sorted(found, key=lambda i: (i["trait"], i["implementation"]))


def contract_paths(out, package):
    """The paths of the contracts of a package: its functions whose name starts with contract_,
    in its modules."""
    doc = json.loads((out / "cargo/doc" / f"{package['crate']}.json").read_bytes())
    found = []

    def walk(module_id, path):
        module = doc["index"].get(str(module_id))
        if not module:
            return
        for child_id in module["inner"]["module"]["items"]:
            child = doc["index"].get(str(child_id))
            if not child or child["crate_id"]:
                continue
            inner = child.get("inner") or {}
            if "module" in inner:
                walk(child_id, path + [child["name"]])
            elif "function" in inner and child["name"].startswith("contract_") \
                    and inner["function"]["sig"].get("output") == {"primitive": "bool"}:
                found.append("::".join(path + [child["name"]]))

    walk(doc["root"], [package["crate"]])
    return sorted(found)


def law_modules(out, package, module=LAWS_MODULE):
    """The laws of a package by module: the functions returning bool directly in each of its
    modules whose path ends with module (lawful::laws), which #check_laws requires to be all
    laws. With the traits that they assume."""
    doc = json.loads((out / "cargo/doc" / f"{package['crate']}.json").read_bytes())
    suffix = module.split("::")
    found = []

    def walk(module_id, path):
        node = doc["index"].get(str(module_id))
        if not node:
            return
        functions = []
        for child_id in node["inner"]["module"]["items"]:
            child = doc["index"].get(str(child_id))
            if not child or child["crate_id"]:
                continue
            inner = child.get("inner") or {}
            if "module" in inner:
                walk(child_id, path + [child["name"]])
            elif "function" in inner and inner["function"]["sig"].get("output") == {"primitive": "bool"}:
                functions.append(child)
        if path[1:][-len(suffix):] == suffix and functions:
            found.append(dict(module="::".join(path), laws=sorted(f["name"] for f in functions),
                              assumes=assumed_traits(doc, functions)))

    walk(doc["root"], [package["crate"]])
    return sorted(found, key=lambda m: m["module"])


def full_metadata(root):
    """cargo metadata with the dependencies: their manifests and their dependency edges."""
    return json.loads(run(root, "cargo", "metadata", "--locked", "--format-version", "1",
                          capture=True))


def document_packages(root, out, cfg, specs):
    """Private rustdoc JSON of the packages specs (name@version: features), workspace members
    or not."""
    if not specs:
        return
    progress = Progress("Documenting")
    enabled = [f"{s.split('@')[0]}/{f}" for s, fs in specs.items()
               for f in package_cfg(cfg, s.split('@')[0])["features"] or () if f in fs]
    code, output = rustdoc_json(root, out / "cargo", sorted(specs), "1", private=True,
                                options=["--features", ",".join(enabled)] if enabled else [],
                                progress=progress)
    progress.clear()
    if code:
        raise Failure(f"cargo doc failed with exit status {code}", output)


def public_path(doc, item_id):
    """The shortest path by which other crates name the item: through public modules and
    public re-exports from the crate root, or else the path of its definition."""
    root = doc["index"][str(doc["root"])]
    todo, seen = [(doc["root"], [root["name"]])], set()
    while todo:
        module_id, path = todo.pop(0)
        if module_id in seen:
            continue
        seen.add(module_id)
        for child_id in doc["index"][str(module_id)]["inner"]["module"]["items"]:
            child = doc["index"].get(str(child_id))
            if not child or child["visibility"] != "public":
                continue
            inner = child.get("inner") or {}
            if "use" in inner:
                use = inner["use"]
                if use["id"] == item_id and not use["is_glob"]:
                    return "::".join(path + [use["name"]])
                target = doc["index"].get(str(use["id"])) if use["id"] is not None else None
                if target and "module" in (target.get("inner") or {}):
                    todo.append((use["id"], path if use["is_glob"] else path + [use["name"]]))
            elif child_id == item_id:
                return "::".join(path + [child["name"]])
            elif "module" in inner:
                todo.append((child_id, path + [child["name"]]))
    known = doc["paths"].get(str(item_id))
    return "::".join(known["path"]) if known else None
