"""Templates of the lawful implementations that a workspace lacks, written into its sources."""

import json
from pathlib import Path
import re
import textwrap

from .term import attempt, status
from .rustdoc import document_packages, full_metadata, public_path, render

def source_text(root, filename, begin, end):
    """The source between two rustdoc span positions (lines and columns from 1), with the
    indentation of its first line."""
    path = Path(filename) if Path(filename).is_absolute() else root / filename
    lines = path.read_text().splitlines()[begin[0] - 1:end[0]]
    lines[-1] = lines[-1][:end[1]]
    lines[0] = " " * (begin[1] - 1) + lines[0][begin[1] - 1:]
    return "\n".join(lines)


def imports(text, name):
    """Whether a module's text imports name with a use declaration."""
    return any(re.search(rf"\b{re.escape(name)}\b", u)
               for u in re.findall(r"^\s*(?:pub(?:\([^)]*\))?\s+)?use\s[^;]*;", text, re.M))


def insert_mod(path, name):
    """Declare the child module name in path, before its test module."""
    text = path.read_text()
    if re.search(rf"^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+{name}\b", text, re.M):
        return
    test = re.search(r"^#\[cfg\(test\)\]", text, re.M)
    at = test.start() if test else len(text)
    head = text[:at].rstrip("\n")
    path.write_text(head + f"\n\nmod {name};\n" + ("\n" + text[at:] if test else ""))


def generic_header(root, span, trait_name):
    """The header of a generic implementation of a base, with its generics, type and where
    clause, for the lawful trait instead: impl<T: B> Base for S<T> { becomes
    impl<T: B> LawfulTrait for S<T> {."""
    text = textwrap.dedent(source_text(root, span["filename"], span["begin"], span["end"]))
    text = text[:text.index("{") + 1]
    i = text.index("impl") + 4
    depth, start = 0, None
    while i < len(text):
        ch = text[i]
        if ch == "<":
            depth += 1
        elif ch == ">" and text[i - 1] != "-":
            depth -= 1
            if depth == 0 and start is None:
                start = i + 1
        elif depth == 0 and start is None and not ch.isspace():
            start = i
        if start is not None and depth == 0 and text.startswith(" for ", i):
            return text[:start].rstrip() + " " + trait_name + text[i:]
        i += 1
    raise ValueError(f"cannot parse the implementation at {span['filename']}:{span['begin'][0]}")

def stubs(root, required):
    """The required methods, with the signatures of their declarations and todo!() bodies."""
    methods = []
    for method in required:
        span = method["span"]
        signature = textwrap.dedent(source_text(root, span["filename"], span["begin"],
                                                span["end"])).rstrip().rstrip(";")
        methods.append(textwrap.indent(signature, "    ") + " {\n        todo!()\n    }\n")
    return methods

def scaffold_impls(root, out, cfg, selected):
    """Write a template implementation of each Lawful* trait for each type that implements the
    trait's base, its first supertrait that is not lawful itself (Block for LawfulBlock), when
    the type has none yet. Each required method of a template is todo!(), so its trait laws are
    unprovable until it is filled in. A template goes into a module lawful beside the type when
    the type's crate depends on the trait's, and after the trait otherwise."""
    meta = full_metadata(root)
    by_id = {p["id"]: p for p in meta["packages"]}
    members = set(meta["workspace_members"])
    crate_of = {p["id"]: next((t["name"].replace("-", "_") for t in p["targets"]
                               if {"lib", "rlib"} & set(t["kind"])), None)
                for p in meta["packages"]}
    by_crate = {}
    for pid, crate in crate_of.items():
        if crate:
            by_crate.setdefault(crate, pid)
    deps = {n["id"]: {d["pkg"] for d in n["deps"]} for n in meta["resolve"]["nodes"]}
    chosen = {pid for pid in members if crate_of.get(pid)
              and (not selected or by_id[pid]["name"] in selected)}

    def spec(pid):
        return f"{by_id[pid]['name']}@{by_id[pid]['version']}"

    def doc_of(pid):
        return json.loads((out / "cargo/doc" / f"{crate_of[pid]}.json").read_bytes())

    # The crates that define Lawful* traits: the chosen packages and their dependencies whose
    # source declares one.
    reach, todo = set(), list(chosen)
    while todo:
        pid = todo.pop()
        if pid not in reach:
            reach.add(pid)
            todo += deps.get(pid, ())
    lawful = set()
    for pid in reach:
        src = Path(by_id[pid]["manifest_path"]).parent / "src"
        if crate_of.get(pid) and src.is_dir() and any(
                re.search(r"\btrait\s+Lawful", p.read_text(errors="ignore"))
                for p in src.rglob("*.rs")):
            lawful.add(pid)
    if not lawful:
        return
    document_packages(root, out, cfg, {spec(p): by_id[p]["features"] for p in chosen | lawful})

    # Each Lawful* trait with a base.
    traits = []
    for lpid in sorted(lawful):
        doc = doc_of(lpid)
        for tid, item in doc["index"].items():
            trait = (item.get("inner") or {}).get("trait")
            if item["crate_id"] or not trait or not (item["name"] or "").startswith("Lawful"):
                continue
            base = next((b["trait_bound"]["trait"] for b in trait["bounds"]
                         if "trait_bound" in b and not b["trait_bound"]["trait"]["path"]
                         .split("::")[-1].startswith("Lawful")), None)
            if not base or str(base["id"]) not in doc["paths"]:
                status("Unmatched", f"{item['name']}: no supertrait names the types it is for",
                       "1;33")
                continue
            known = doc["paths"][str(base["id"])]
            base_crate = (doc["external_crates"][str(known["crate_id"])]["name"]
                          if known["crate_id"] else crate_of[lpid])
            required = [doc["index"][str(i)] for i in trait["items"]
                        if ((doc["index"].get(str(i)) or {}).get("inner") or {}).get("function")
                        and not doc["index"][str(i)]["inner"]["function"]["has_body"]]
            # Lawful bounds on associated types of other supertraits: Read<Cfg: LawfulBlockCfg<Self>>.
            constraints = []
            for bound in trait["bounds"]:
                outer = (bound.get("trait_bound") or {}).get("trait") or {}
                if str(outer.get("id")) not in doc["paths"]:
                    continue
                for c in ((outer.get("args") or {}).get("angle_bracketed") or {}).get("constraints", []):
                    for inner in ((c.get("binding") or {}).get("constraint") or []):
                        t = (inner.get("trait_bound") or {}).get("trait")
                        if t and t["path"].split("::")[-1].startswith("Lawful"):
                            args = ((t.get("args") or {}).get("angle_bracketed") or {}).get("args", [])
                            constraints.append(dict(
                                bound="::".join(doc["paths"][str(outer["id"])]["path"]),
                                name=c["name"], id=t["id"],
                                args=[render(x.get("type"), doc["paths"]) for x in args]))
            traits.append(dict(pid=lpid, doc=doc, item=item, id=int(tid),
                               path="::".join(doc["paths"][tid]["path"]),
                               base="::".join(known["path"]), base_pid=by_crate.get(base_crate),
                               required=required, constraints=constraints))
    if not traits:
        return
    bases = {t["base_pid"] for t in traits if t["base_pid"]} - chosen - lawful
    document_packages(root, out, cfg, {spec(p): by_id[p]["features"] for p in bases})

    # The implementations: of each base, to match, and of each Lawful* trait, to skip.
    impls = []
    for pid in sorted(chosen | lawful | bases):
        doc = doc_of(pid)
        for item in doc["index"].values():
            impl = (item.get("inner") or {}).get("impl")
            if item["crate_id"] or not impl or not impl.get("trait") or impl.get("blanket_impl") \
                    or impl.get("is_synthetic"):
                continue
            trait = doc["paths"].get(str(impl["trait"]["id"]))
            ty = impl["for"].get("resolved_path")
            if not trait or not ty:
                continue
            known = doc["paths"].get(str(ty["id"]))
            impls.append(dict(pid=pid, doc=doc, item=item, trait="::".join(trait["path"]),
                              ty=ty, ty_path="::".join(known["path"]) if known else ty["path"],
                              generic=bool(impl["generics"]["params"] or ty["args"])))
    done = {(i["trait"], i["ty_path"]) for i in impls}
    # Files of generic templates beside their type, which name what the parent module names.
    edits, glob, editions = {}, set(), {}
    for trait in traits:
        name = trait["item"]["name"]
        for impl in sorted(impls, key=lambda i: i["ty_path"]):
            if impl["trait"] != trait["base"] or (trait["path"], impl["ty_path"]) in done                     or not {impl["pid"], trait["pid"]} & chosen:
                continue
            if impl["generic"] and impl["pid"] not in chosen:
                status("Skipped", f"{name} for generic {impl['ty_path']}: write it by hand",
                       "1;33")
                continue
            host, lpid = impl["pid"], trait["pid"]
            beside = host != lpid and host in members and lpid in deps.get(host, ())
            if not beside and lpid not in members:
                status("Skipped", f"{name} for {impl['ty_path']}: no workspace crate names both",
                       "1;33")
                continue
            ty_crate = impl["ty_path"].split("::")[0]
            parent = None
            if beside:
                parent = Path(impl["item"]["span"]["filename"])
                parent = parent if parent.is_absolute() else root / parent
                file = (parent.parent if parent.name in ("lib.rs", "mod.rs", "main.rs")
                        else parent.parent / parent.stem) / "lawful.rs"
                trait_name = public_path(trait["doc"], trait["id"])
            else:
                file = Path(trait["item"]["span"]["filename"])
                file = file if file.is_absolute() else root / file
                trait_name = name
            short = impl["ty_path"].split("::")[-1]
            defined = (impl["doc"]["index"].get(str(impl["ty"]["id"])) or {}).get("span") or {}
            if beside and defined.get("filename") == impl["item"]["span"]["filename"]:
                ty_name = "super::" + short
            elif imports(file.read_text() if file.exists() else "", short):
                ty_name = short
            elif ty_crate == crate_of[host if beside else lpid]:
                ty_name = "crate::" + "::".join(impl["ty_path"].split("::")[1:])
            else:
                owner = impl["doc"] if crate_of[impl["pid"]] == ty_crate else None
                ty_name = (public_path(owner, impl["ty"]["id"]) if owner else None) \
                    or impl["ty_path"]
            methods = stubs(root, trait["required"])
            base = trait["base"].split("::")[-1]
            base = trait["base"] if base == short else base
            todo = ("Replace\n/// each `todo!()` with what production computes, then prove the trait laws "
                    "with\n/// `cargo lawful check`.\n") if methods else (
                "Prove its\n/// trait laws with `cargo lawful check`, or remove it if they do not hold "
                "of the type.\n")
            template = (f"/// Scaffolded by `cargo lawful init`: `{short}` implements `{base}`. "
                        + todo
                        + ("#[allow(unused_variables, reason = \"a template of cargo lawful init\")]\n"
                           if methods else "")
                        + (generic_header(root, impl["item"]["span"], trait_name)
                           if impl["generic"] else f"impl {trait_name} for {ty_name} {{")
                        + ("\n" + "\n".join(methods) if methods else "") + "}\n")
            for c in trait["constraints"]:
                bound = next((i for i in impls if i["trait"] == c["bound"]
                              and i["ty_path"] == impl["ty_path"]), None)
                assoc = next((x for x in (impl["doc"]["index"].get(str(i)) for i in
                                          bound["item"]["inner"]["impl"]["items"]) if bound
                              and x and x["name"] == c["name"]
                              and "assoc_type" in (x.get("inner") or {})), None) if bound else None
                ctrait = trait["doc"]["index"].get(str(c["id"]))
                if not assoc or not ctrait or not assoc["inner"]["assoc_type"].get("type"):
                    status("Skipped", f"{ctrait['name'] if ctrait else c['id']} for the {c['name']} "
                           f"of {impl['ty_path']}: write it by hand", "1;33")
                    continue
                target = render(assoc["inner"]["assoc_type"]["type"], impl["doc"]["paths"])
                cname = public_path(trait["doc"], c["id"]) if beside else ctrait["name"]
                args = ", ".join(ty_name if x == "Self" else x for x in c["args"])
                cmethods = stubs(root, [trait["doc"]["index"][str(i)] for i in
                                        ctrait["inner"]["trait"]["items"]
                                        if ((trait["doc"]["index"].get(str(i)) or {}).get("inner")
                                            or {}).get("function")
                                        and not trait["doc"]["index"][str(i)]["inner"]["function"]["has_body"]])
                template += (f"\n/// Scaffolded by `cargo lawful init`: `{name}` requires the `{c['name']}` of "
                             f"`{short}`\n/// to implement `{ctrait['name']}`. Its defaults say the trait laws hold "
                             "of every value: override\n/// a method where they do not.\n"
                             + ("#[allow(unused_variables, reason = \"a template of cargo lawful init\")]\n"
                                if cmethods else "")
                             + f"impl {cname}{'<' + args + '>' if args else ''} for {target} {{"
                             + ("\n" + "\n".join(cmethods) if cmethods else "") + "}\n")
            after = None if beside else trait["item"]["span"]["end"][0]
            edits.setdefault(file, []).append((after, template, parent))
            if impl["generic"] and beside:
                glob.add(file)
            editions[file] = by_id[host if beside else lpid]["edition"]
            done.add((trait["path"], impl["ty_path"]))
            shown = file.relative_to(root) if file.is_relative_to(root) else file
            status("Scaffolded", f"{name} for {impl['ty_path']} in {shown}")
    for file, items in edits.items():
        lines = file.read_text().splitlines(keepends=True) if file.exists() else \
            ["//! Implementations of lawful traits, scaffolded by `cargo lawful init`.\n"]
        if file in glob and not any(re.match(r"\s*use super::\*;", line) for line in lines):
            at = next((i for i, line in enumerate(lines) if not line.startswith("//!")), len(lines))
            lines[at:at] = ["\n", "use super::*;\n"]
        # Reversed, so templates after the same line keep their order.
        for after, template, _ in sorted(reversed([i for i in items if i[0] is not None]),
                                         key=lambda i: -i[0]):
            lines[after:after] = ["\n", template]
        text = "".join(lines)
        for after, template, _ in items:
            if after is None:
                text = text.rstrip("\n") + "\n\n" + template
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)
        for _, _, parent in items:
            if parent:
                insert_mod(parent, "lawful")
        # Lay out the templates as rustfmt does; the configuration of the workspace applies.
        attempt(root, "rustfmt", "--edition", editions[file], file)
