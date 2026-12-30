"""cargo lawful impact and probe: what a change touches, and whether one function extracts."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from .config import BUNDLE, camel, CONFIG, packages, PROBE
from .term import run, status
from .store import load, save
from .rustdoc import document
from .patterns import (
    hints,
    name_pattern,
    pattern_elements,
    pattern_matches,
    shared_options,
    span_of,
)
from .assumptions import tier_of
from .derive import derive_and_extract, opaque_functions

def production_functions(out, directory, paths, cfg):
    """The production functions of the Rust files paths of directory, by file: dicts of name (as
    the audit report displays it), start and end (lines), is_async, kind (fn, method or trait) and modules
    (the inline modules around it) and digest (of its tokens without comments). Files of lawful modules, tests and benchmarks have none."""
    found = {}
    if not paths:
        return found
    command = ["cargo", "run", "--quiet", "--release", "--locked",
               "--manifest-path", BUNDLE / "lint/diff/Cargo.toml", "--target-dir", out / "lint", "--"]
    for feature in (cfg or {}).get("lint", {}).get("diff", {}).get("ignored-features", []):
        command += ["--ignore-feature", feature]
    result = subprocess.run([str(a) for a in [*command, "--functions", *paths]], cwd=directory,
                            env={**os.environ, "RUSTFLAGS": ""}, capture_output=True, text=True)
    if result.returncode not in (0, 1):
        raise ValueError(f"listing the functions failed: {result.stderr.strip()[-2000:]}")
    for line in result.stderr.splitlines():
        if "cannot parse" in line:
            status("Skipped", line, "1;33")
    for line in result.stdout.splitlines():
        path, start, end, mode, kind, modules, name, digest = line.split("\t")
        found.setdefault(path, []).append(dict(
            name=name, start=int(start), end=int(end), is_async=mode == "async", kind=kind,
            modules=[m for m in modules.split("::") if m], digest=digest))
    return found


HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")


def changed_lines(root, base, head):
    """The lines of each Rust file that differ between base and head (the working tree without
    head), as ranges of the lines of head with whether head has them: a deletion is the two lines
    around it, which head only kept."""
    text = run(root, "git", "diff", "--no-renames", "--no-ext-diff", "--unified=0", "--relative",
               base, *([head] if head else []), "--", "*.rs", capture=True)
    changed, path = {}, None
    for line in text.splitlines():
        if line.startswith("+++ "):
            path = line[6:] if line.startswith("+++ b/") else None
        elif path and (match := HUNK.match(line)):
            start, count = int(match[1]), int(match[2] if match[2] is not None else 1)
            changed.setdefault(path, []).append(
                (start, start + count - 1, True) if count else (start, start + 1, False))
    if not head:
        for path in run(root, "git", "ls-files", "--others", "--exclude-standard", "--", "*.rs",
                        capture=True).splitlines():
            changed[path] = [(1, sys.maxsize, True)]
    return changed


def read_traces(out):
    """The traces that cargo lawful audit left: the functions each law reaches, and how each
    law is linked to production."""
    rows, links = [], {}
    for path in sorted((out / "audit").glob("*.tsv")):
        if path.name == "links.tsv":
            for line in path.read_text().splitlines():
                fields = line.split("\t", 2)
                if len(fields) == 3:
                    links[fields[0], fields[1]] = fields[2]
            continue
        found, modules = [], {}
        for line in path.read_text().splitlines():
            fields = line.split("\t")
            if len(fields) == 8 and fields[0] in ("fn", "type") and fields[5].isdigit() and fields[6].isdigit():
                _, law, lean, rust, file, start, stop, _ = fields
                # The row of a law itself names its module; a trait law has none.
                if lean.endswith(f".{law}"):
                    modules[law] = lean[:-len(law) - 1].replace(".", "::")
                found.append(dict(law=law, rust=rust, file=file, start=int(start), stop=int(stop)))
        rows += [dict(row, module=modules[row["law"]]) for row in found if row["law"] in modules]
    return rows, links


def reaching(function, path, rows, exact):
    """The laws whose trace reaches the function of path: by its lines if the traces are of this
    source, and otherwise by its name and the name of its type."""
    simple = function["name"].rsplit("::", 1)[-1]
    owner = re.match(r"<?(\w+)", function["name"])[1] if function["kind"] == "method" else ""
    found = set()
    for row in rows:
        if row["file"] != path:
            continue
        if exact:
            hit = row["start"] <= function["end"] and function["start"] <= row["stop"]
        else:
            hit = row["rust"].rsplit("::", 1)[-1] == simple and owner in row["rust"]
        if hit:
            found.add((row["module"], row["law"]))
    return sorted(found)


def changed_functions(root, out, cfg, revisions, current):
    """The production functions that differ between two revisions, each with the laws that reach
    it and those that rely on it through a refinement: the result of impact, as its JSON has it.
    current says whether the traces are of this source."""
    base, _, head = revisions.partition("..")
    changed = changed_lines(root, base, head or None)

    def checkout(revision, directory):
        for path in changed:
            shown = subprocess.run(["git", "show", f"{revision}:./{path}"], cwd=root, capture_output=True)
            if not shown.returncode:
                (directory / path).parent.mkdir(parents=True, exist_ok=True)
                (directory / path).write_bytes(shown.stdout)
        return directory

    with tempfile.TemporaryDirectory(dir=out) as before, tempfile.TemporaryDirectory(dir=out) as after:
        listed = production_functions(out, checkout(head, Path(after)) if head else root,
                                      sorted(changed), cfg)
        # A function whose tokens are those of base differs only in comments or formatting.
        before = production_functions(out, checkout(base, Path(before)), sorted(changed), cfg)
    old = {(path, *f["modules"], f["name"], f["digest"]) for path, found in before.items() for f in found}
    kept = {(path, *f["modules"], f["name"]) for path, found in listed.items() for f in found}
    removed = sorted({f"{f['name']} of {path}" for path, found in before.items() for f in found
                      if (path, *f["modules"], f["name"]) not in kept})
    rows, links = read_traces(out)
    exact = current and not head
    refinements = (cfg or {}).get("coverage", {}).get("refinements", [])
    report, comments = [], 0
    for path in sorted(changed):
        for function in listed.get(path, []):
            touched = [added for start, end, added in changed[path]
                       if start <= function["end"] and function["start"] <= end]
            if not touched:
                continue
            if (path, *function["modules"], function["name"], function["digest"]) in old:
                comments += any(touched)
                continue
            laws = reaching(function, path, rows, exact)
            through = {}
            for refinement in refinements:
                if (refinement["module"], refinement["law"]) in laws:
                    mark = f"(`{refinement['law']}`)"
                    through[refinement["law"]] = sorted(
                        law for (module, law), link in links.items()
                        if module == refinement["module"] and mark in link)
            report.append(dict(
                function=function["name"], file=path, lines=[function["start"], function["end"]],
                is_async=function["is_async"],
                laws=[dict(module=m, law=c, link=links.get((m, c), "")) for m, c in laws],
                through=through))
    return dict(base=base, head=head or None,
                traces="current" if exact else "stale" if rows else "none", functions=report,
                only_comments=comments, removed=removed,
                other_files=sorted(path for path in changed if path not in listed))


def impact(root, out, cfg, revisions, current, as_json):
    """Report the production functions that differ between two revisions, and for each the laws
    that reach it, how they are linked to production, or that none does."""
    found = changed_functions(root, out, cfg, revisions, current)
    if as_json:
        print(json.dumps(found, indent=2))
        return
    base, head, report = found["base"], found["head"], found["functions"]
    comments, removed, outside = found["only_comments"], found["removed"], found["other_files"]
    rows, exact = found["traces"] != "none", found["traces"] == "current"
    reached = [r for r in report if r["laws"]]
    unreached = [r for r in report if not r["laws"]]
    print(f"{len(report)} production functions differ between {base} and {head or 'the working tree'}, "
          f"in {len({r['file'] for r in report})} files"
          + (f" ({comments} more only in comments)" if comments else ""))
    if not rows:
        print("No traces of laws: run cargo lawful check and cargo lawful audit to learn which "
              "laws reach them.")
    elif not exact:
        print("The traces of laws are not of this source: functions are matched by name. Run cargo "
              "lawful check and cargo lawful audit for the lines.")

    def where(r):
        return f"{r['file']}:{r['lines'][0]}-{r['lines'][1]}"

    if reached:
        print("\nReached by laws (prove these again, and see whether their statements still say enough):")
    for r in reached:
        print(f"  {r['function']}  {where(r)}")
        for module in sorted({c["module"] for c in r["laws"]}):
            names = [c["law"] for c in r["laws"] if c["module"] == module]
            print(f"    {len(names)} law{'s'[:len(names) != 1]} of {module} run{'s'[:len(names) == 1]} it: "
                  f"{', '.join(names)}")
        for law, dependents in r["through"].items():
            if dependents:
                print(f"    {len(dependents)} more rely on it through the refinement {law}: "
                      f"{', '.join(dependents)}")
    if unreached:
        print("\nReached by no law (candidates for a new law: cargo lawful probe <file>:<line> tells "
              "whether one extracts):")
    for r in unreached:
        print(f"  {r['function']}  {where(r)}{'  async' if r['is_async'] else ''}")
    if removed:
        print("\nNo longer there (a law or a model that named one is out of date): " + ", ".join(removed))
    if outside:
        print("\nOther Rust files that differ (lawful modules, tests, or without a function that "
              "differs): " + ", ".join(outside))


def probe_pattern(root, out, cfg, metadata, target, selected):
    """The package and the Charon pattern that target names: a pattern such as
    my_crate::module::_::method with -p, or <file>:<line> of a function, as cargo lawful impact
    prints it. Returns them with the function of the file, if target names one."""
    libs = packages(root, metadata, None)
    match = re.fullmatch(r"(.+\.rs):(\d+)", target)
    if not match:
        if not selected or len(selected) != 1:
            raise ValueError("probe takes <file>:<line>, or a pattern with one -p PACKAGE")
        [package] = packages(root, metadata, selected)
        pattern = re.sub(r"^crate(?=::)", package["crate"], target)
        return package, pattern, None
    path, line = (Path.cwd() / match[1]).resolve(), int(match[2])
    if not path.is_file() or not path.is_relative_to(root):
        raise ValueError(f"{match[1]} is not a file of the workspace")
    relative = str(path.relative_to(root))
    functions = production_functions(out, root, [relative], cfg).get(relative, [])
    inside = [f for f in functions if f["start"] <= line <= f["end"]]
    if not inside:
        raise ValueError(f"no production function of {relative} holds line {line}")
    function = inside[0]
    owners = [p for p in libs if path.is_relative_to(Path(p["manifest_path"]).parent / "src")]
    if not owners:
        raise ValueError(f"{relative} is in the src directory of no library package")
    package = max(owners, key=lambda p: len(p["manifest_path"]))
    parts = list(path.relative_to(Path(package["manifest_path"]).parent / "src").with_suffix("").parts)
    if parts[-1] in ("mod", "lib"):
        parts.pop()
    name = function["name"]
    last = name.rsplit("::", 1)[-1]
    function = dict(function, file=relative, last=last)
    if function["kind"] == "method":
        return package, method_start(root, out, cfg, package, function), function
    item = [name.split("::")[0], last] if function["kind"] == "trait" else [last]
    pattern = "::".join([package["crate"], *parts, *function["modules"], *item])
    return package, pattern, function


def method_start(root, out, cfg, package, function):
    """Where Charon starts for a method of an implementation, which the file does not tell: Charon
    resolves a method through its type, wherever the implementation is, and a method of a trait
    implementation through the implementation alone. The compiler names both, in the private
    rustdoc JSON of the package. Returns <path of the type>::<method>, or {impl <trait> for
    <type>}, which is every implementation of the trait for the type."""
    document(root, out, cfg, [package], verb=None)
    doc = json.loads((out / "cargo/doc" / f"{package['crate']}.json").read_bytes())

    def at(item):
        span = item.get("span") or {}
        return (not item["crate_id"] and item.get("name") == function["last"]
                and "function" in (item.get("inner") or {}) and span.get("filename")
                and (root / span["filename"]).resolve() == (root / function["file"]).resolve()
                and function["start"] <= span["begin"][0] <= function["end"])

    found = [item for item in doc["index"].values() if at(item)]
    impls = [item["inner"]["impl"] for item in doc["index"].values()
             if "impl" in (item.get("inner") or {})
             and any(f["id"] in item["inner"]["impl"]["items"] for f in found)]
    where = f"{function['file']}:{function['start']}"
    if len(impls) != 1:
        raise ValueError(f"the documentation of {package['name']} has {len(impls)} implementations "
                         f"with a method {function['last']} at {where}: is it compiled with cfg(lawful) "
                         "and without features?")
    [impl] = impls

    def path_of(ty):
        known = doc["paths"].get(str((ty or {}).get("id")))
        return "::".join(known["path"]) if known else None

    owner = path_of(impl["for"].get("resolved_path"))
    if not impl.get("trait"):
        if not owner:
            raise ValueError(f"{where}: the implementation is of no named type; name the method by "
                             "a pattern with -p")
        return f"{owner}::{function['last']}"
    trait = path_of(impl["trait"]) or impl["trait"]["path"]
    return f"{{impl {trait} for {owner or '_'}}}"


def probe(root, out, cfg, metadata, target, selected, part):
    """Extract one function without a law about it, and report what it takes: whether Charon,
    Aeneas and Lean accept it, which options that needed, and which functions it calls stay
    opaque. It writes beside the extraction of the package, not over it."""
    package, pattern, function = probe_pattern(root, out, cfg, metadata, target, selected)
    name = package["name"] + (f".{part}" if part else "")
    if part and part not in cfg["package"].get(package["name"], {}).get("part", {}):
        raise ValueError(f"[package.{package['name']}] has no part {part}")
    status("Probing", f"{pattern} of {package['name']}")
    if function and function["is_async"]:
        status("Note", f"{function['name']} is async: Charon and Aeneas translate no async code, so "
               "expect a failure, or a function left without a body", "1;33")
    entry = dict(package=name + PROBE, cargo=package["name"], crate=package["crate"],
                 manifest=package["manifest_path"], lib=camel(package["crate"]) + "Probe",
                 impls=[], contracts=[], laws=[dict(module=pattern, laws=[], assumes={})])
    # Each probe derives its options afresh: those that another function needed are not its own.
    saved = load(out / "derived.json")
    if saved and saved.get("charon", {}).pop(entry["package"], None) is not None:
        save(out / "derived.json", saved)
    try:
        derive_and_extract(root, out, dict(cfg, probe=True), package, entry)
    except (ValueError, subprocess.CalledProcessError) as error:
        hints(getattr(error, "output", ""))
        if shared := shared_options(cfg, package["name"]):
            status("Hint", f"{CONFIG} has no [package.{package['name']}], and the probe ran without "
                   f"options. Other packages give Charon: {', '.join(shared[:8])}. Add the table with "
                   "those that name what this function reaches, and probe again", "1;36")
        if "no derived option repairs it" not in str(error):
            status("Failed", str(error), "1;31")
        raise ValueError(f"{pattern} does not extract") from None
    crate = json.loads((out / f"{package['crate']}.llbc").read_bytes())["translated"]

    def opaque(decl):
        return decl["body"] == "Opaque" or (isinstance(decl["body"], dict) and "Opaque" in decl["body"])

    decls = [d for d in crate["fun_decls"] if d]
    if function:
        # The function of the file, by where the translation says it is: the pattern of an
        # implementation names the other methods too.
        files = {f["id"]: f["name"]["Local"] for f in crate["files"]
                 if isinstance(f.get("name"), dict) and "Local" in f["name"]}
        here = (root / function["file"]).resolve()

        def at(decl):
            name, where = decl["item_meta"]["name"], span_of(decl["item_meta"])
            return (where and where[0] in files and (root / files[where[0]]).resolve() == here
                    and function["start"] <= where[1][0] <= function["end"]
                    and name[-1].get("Ident", [None])[0] == function["last"])

        targets = [d for d in decls if at(d)]
        pattern = name_pattern(targets[0]["item_meta"]["name"]) if targets else pattern
    else:
        targets = [d for d in decls if pattern_matches(pattern, d["item_meta"]["name"])]
    if not targets:
        last = pattern_elements(pattern)[-1]
        near = sorted({name_pattern(d["item_meta"]["name"]) for d in decls
                       if d["item_meta"]["name"][-1].get("Ident", [None])[0] == last})
        raise ValueError(f"{pattern} names no function of the translation"
                         + (f"; did you mean {', '.join(near[:4])}?" if near else ""))
    bodies = [d for d in targets if not opaque(d)]
    generated = out / "gen" / entry["package"]
    derived = (load(out / "derived.json") or {}).get("charon", {}).get(entry["package"], [])
    for option in derived:
        status("Needed", option, "1;33")
    left = opaque_functions(out, entry)
    # Those of the crate first: its own code is what a law about it most likely reads.
    left.sort(key=lambda item: (not item.startswith(package["crate"] + "::"), item))
    for item in left[:12]:
        status("Opaque", item, "1;33")
    if left:
        # Whose code a proof would have to assume or include: that of the workspace weighs most.
        workspace = {p["crate"] for p in packages(root, metadata, None)}
        own = sum(tier_of(item, workspace) == "target" for item in left)
        status("Opaque", f"{own} of the workspace, {len(left) - own} of its dependencies", "1;33")
        status("Opaque", (f"and {len(left) - 12} more; " if len(left) > 12 else "") +
               f"a proof that reads what one returns needs its --include, a contract or "
               f"-abstract-externals (all are in {generated / 'FunsExternal.lean'})", "1;33")
    sorries = len(re.findall(r"\bsorry\b", (generated / "Funs.lean").read_text()))
    if sorries:
        status("Note", f"Aeneas left {sorries} sorry in {generated / 'Funs.lean'}: bodies it could not "
               "translate", "1;33")
    if not bodies:
        raise ValueError(f"{pattern} is translated without a body: no law can read what it does")
    status("Extracts", f"{pattern}: {len(bodies)} of {len(targets)} functions it names have a body, with "
           f"{len(decls)} functions in all, {len(left)} of them opaque (see {generated})")
    return True
