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

def required_methods(doc, trait):
    """The methods of a trait of doc that have no body: those an implementation must supply."""
    return [doc["index"][str(i)] for i in trait["items"]
            if ((doc["index"].get(str(i)) or {}).get("inner") or {}).get("function")
            and not doc["index"][str(i)]["inner"]["function"]["has_body"]]


def lawful_constraints(doc, trait):
    """The lawful bounds on associated types of the other supertraits of a trait, such as
    Read<Cfg: LawfulBlockCfg<Self>>: the supertrait, the associated type, the lawful trait and its
    arguments."""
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
    return constraints


ALLOW_UNUSED = "#[allow(unused_variables, reason = \"a template of cargo lawful init\")]\n"


class Scaffolder:
    """The packages of a workspace and their dependencies, for writing the templates of the
    lawful implementations that the selected packages lack."""

    def __init__(self, root, out, cfg, selected):
        self.root, self.out, self.cfg = root, out, cfg
        meta = full_metadata(root)
        self.by_id = {p["id"]: p for p in meta["packages"]}
        self.members = set(meta["workspace_members"])
        self.crate_of = {p["id"]: next((t["name"].replace("-", "_") for t in p["targets"]
                                        if {"lib", "rlib"} & set(t["kind"])), None)
                         for p in meta["packages"]}
        self.by_crate = {}
        for pid, crate in self.crate_of.items():
            if crate:
                self.by_crate.setdefault(crate, pid)
        self.deps = {n["id"]: {d["pkg"] for d in n["deps"]} for n in meta["resolve"]["nodes"]}
        self.chosen = {pid for pid in self.members if self.crate_of.get(pid)
                       and (not selected or self.by_id[pid]["name"] in selected)}

    def document(self, pids):
        """Write the private rustdoc JSON of the packages pids."""
        document_packages(self.root, self.out, self.cfg, {
            f"{self.by_id[p]['name']}@{self.by_id[p]['version']}": self.by_id[p]["features"]
            for p in pids})

    def doc_of(self, pid):
        """The private rustdoc JSON of a package, which document wrote."""
        return json.loads((self.out / "cargo/doc" / f"{self.crate_of[pid]}.json").read_bytes())

    def lawful_crates(self):
        """The crates that define Lawful* traits: the chosen packages and their dependencies whose
        source declares one."""
        reach, todo = set(), list(self.chosen)
        while todo:
            pid = todo.pop()
            if pid not in reach:
                reach.add(pid)
                todo += self.deps.get(pid, ())
        lawful = set()
        for pid in reach:
            src = Path(self.by_id[pid]["manifest_path"]).parent / "src"
            if self.crate_of.get(pid) and src.is_dir() and any(
                    re.search(r"\btrait\s+Lawful", p.read_text(errors="ignore"))
                    for p in src.rglob("*.rs")):
                lawful.add(pid)
        return lawful

    def traits(self, lawful):
        """Each Lawful* trait of the crates lawful that has a base: its first supertrait that is
        not lawful itself, which names the types the trait is for."""
        traits = []
        for lpid in sorted(lawful):
            doc = self.doc_of(lpid)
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
                              if known["crate_id"] else self.crate_of[lpid])
                traits.append(dict(pid=lpid, doc=doc, item=item, id=int(tid),
                                   path="::".join(doc["paths"][tid]["path"]),
                                   base="::".join(known["path"]), base_pid=self.by_crate.get(base_crate),
                                   required=required_methods(doc, trait),
                                   constraints=lawful_constraints(doc, trait)))
        return traits

    def implementations(self, pids):
        """The local implementations of traits for named types in the packages pids: of each base,
        to match, and of each Lawful* trait, to skip."""
        impls = []
        for pid in sorted(pids):
            doc = self.doc_of(pid)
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
        return impls

    def place(self, trait, impl):
        """Where the template of trait for the type of impl goes, and how it names the trait and
        the type there: beside the type (in lawful.rs, which parent then declares) when the
        type's crate depends on the trait's, and after the trait otherwise. None, with the reason
        reported, when no workspace crate names both."""
        name, host, lpid = trait["item"]["name"], impl["pid"], trait["pid"]
        beside = host != lpid and host in self.members and lpid in self.deps.get(host, ())
        if not beside and lpid not in self.members:
            status("Skipped", f"{name} for {impl['ty_path']}: no workspace crate names both", "1;33")
            return None
        ty_crate = impl["ty_path"].split("::")[0]
        parent = None
        if beside:
            parent = Path(impl["item"]["span"]["filename"])
            parent = parent if parent.is_absolute() else self.root / parent
            file = (parent.parent if parent.name in ("lib.rs", "mod.rs", "main.rs")
                    else parent.parent / parent.stem) / "lawful.rs"
            trait_name = public_path(trait["doc"], trait["id"])
        else:
            file = Path(trait["item"]["span"]["filename"])
            file = file if file.is_absolute() else self.root / file
            trait_name = name
        short = impl["ty_path"].split("::")[-1]
        defined = (impl["doc"]["index"].get(str(impl["ty"]["id"])) or {}).get("span") or {}
        if beside and defined.get("filename") == impl["item"]["span"]["filename"]:
            ty_name = "super::" + short
        elif imports(file.read_text() if file.exists() else "", short):
            ty_name = short
        elif ty_crate == self.crate_of[host if beside else lpid]:
            ty_name = "crate::" + "::".join(impl["ty_path"].split("::")[1:])
        else:
            owner = impl["doc"] if self.crate_of[impl["pid"]] == ty_crate else None
            ty_name = (public_path(owner, impl["ty"]["id"]) if owner else None) \
                or impl["ty_path"]
        return dict(file=file, parent=parent, beside=beside, trait_name=trait_name, ty_name=ty_name,
                    edition=self.by_id[host if beside else lpid]["edition"])

    def template(self, trait, impl, impls, place):
        """The text of the implementation of trait for the type of impl, each required method a
        todo!(), followed by those of the lawful traits that trait requires of its associated
        types."""
        name, short = trait["item"]["name"], impl["ty_path"].split("::")[-1]
        methods = stubs(self.root, trait["required"])
        base = trait["base"].split("::")[-1]
        base = trait["base"] if base == short else base
        todo = ("Replace\n/// each `todo!()` with what production computes, then prove the trait laws "
                "with\n/// `cargo lawful check`.\n") if methods else (
            "Prove its\n/// trait laws with `cargo lawful check`, or remove it if they do not hold "
            "of the type.\n")
        template = (f"/// Scaffolded by `cargo lawful init`: `{short}` implements `{base}`. "
                    + todo
                    + (ALLOW_UNUSED if methods else "")
                    + (generic_header(self.root, impl["item"]["span"], place["trait_name"])
                       if impl["generic"] else f"impl {place['trait_name']} for {place['ty_name']} {{")
                    + ("\n" + "\n".join(methods) if methods else "") + "}\n")
        for c in trait["constraints"]:
            template += self.constraint_template(trait, impl, impls, place, c)
        return template

    def constraint_template(self, trait, impl, impls, place, c):
        """The implementation of the lawful trait of the constraint c for the associated type
        that the type of impl gives it, or nothing, with the reason reported."""
        name, short = trait["item"]["name"], impl["ty_path"].split("::")[-1]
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
            return ""
        target = render(assoc["inner"]["assoc_type"]["type"], impl["doc"]["paths"])
        cname = public_path(trait["doc"], c["id"]) if place["beside"] else ctrait["name"]
        args = ", ".join(place["ty_name"] if x == "Self" else x for x in c["args"])
        cmethods = stubs(self.root, required_methods(trait["doc"], ctrait["inner"]["trait"]))
        return (f"\n/// Scaffolded by `cargo lawful init`: `{name}` requires the `{c['name']}` of "
                f"`{short}`\n/// to implement `{ctrait['name']}`. Its defaults say the trait laws hold "
                "of every value: override\n/// a method where they do not.\n"
                + (ALLOW_UNUSED if cmethods else "")
                + f"impl {cname}{'<' + args + '>' if args else ''} for {target} {{"
                + ("\n" + "\n".join(cmethods) if cmethods else "") + "}\n")

    def write(self, file, items, use_parent, edition):
        """Write the templates items of one file: (the line after which one goes, or None for the
        end, the template, the file that must declare the module). With use_parent the file names
        what its parent module names."""
        lines = file.read_text().splitlines(keepends=True) if file.exists() else \
            ["//! Implementations of lawful traits, scaffolded by `cargo lawful init`.\n"]
        if use_parent and not any(re.match(r"\s*use super::\*;", line) for line in lines):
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
        attempt(self.root, "rustfmt", "--edition", edition, file)


def scaffold_impls(root, out, cfg, selected):
    """Write a template implementation of each Lawful* trait for each type that implements the
    trait's base, its first supertrait that is not lawful itself (Block for LawfulBlock), when
    the type has none yet. Each required method of a template is todo!(), so its trait laws are
    unprovable until it is filled in. A template goes into a module lawful beside the type when
    the type's crate depends on the trait's, and after the trait otherwise."""
    scaffolder = Scaffolder(root, out, cfg, selected)
    chosen = scaffolder.chosen
    lawful = scaffolder.lawful_crates()
    if not lawful:
        return
    scaffolder.document(chosen | lawful)
    traits = scaffolder.traits(lawful)
    if not traits:
        return
    bases = {t["base_pid"] for t in traits if t["base_pid"]} - chosen - lawful
    scaffolder.document(bases)
    impls = scaffolder.implementations(chosen | lawful | bases)
    done = {(i["trait"], i["ty_path"]) for i in impls}
    # Files of generic templates beside their type, which name what the parent module names.
    edits, glob, editions = {}, set(), {}
    for trait in traits:
        name = trait["item"]["name"]
        for impl in sorted(impls, key=lambda i: i["ty_path"]):
            if impl["trait"] != trait["base"] or (trait["path"], impl["ty_path"]) in done \
                    or not {impl["pid"], trait["pid"]} & chosen:
                continue
            if impl["generic"] and impl["pid"] not in chosen:
                status("Skipped", f"{name} for generic {impl['ty_path']}: write it by hand", "1;33")
                continue
            place = scaffolder.place(trait, impl)
            if not place:
                continue
            file = place["file"]
            after = None if place["beside"] else trait["item"]["span"]["end"][0]
            edits.setdefault(file, []).append(
                (after, scaffolder.template(trait, impl, impls, place), place["parent"]))
            if impl["generic"] and place["beside"]:
                glob.add(file)
            editions[file] = place["edition"]
            done.add((trait["path"], impl["ty_path"]))
            shown = file.relative_to(root) if file.is_relative_to(root) else file
            status("Scaffolded", f"{name} for {impl['ty_path']} in {shown}")
    for file, items in edits.items():
        scaffolder.write(file, items, file in glob, editions[file])
