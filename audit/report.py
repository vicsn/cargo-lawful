#!/usr/bin/env python3
"""Export a trusted-code audit report for one or more crates from cargo lawful's extraction.

Inputs:
  --input    JSON manifest written by `cargo lawful audit`
  --format   md (default), json, or pdf (needs Typst on PATH, and --output)
  --output   output file path (default: stdout)
"""

import argparse
import collections
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT_DIR / "coverage"))
sys.path.insert(1, str(ROOT_DIR))
from cargo_lawful.patterns import pattern_elements  # noqa: E402
from trusted import ROLES, is_lawful, repo_path, role  # noqa: E402
from public import Crate as PublicCrate, crate_of, frontier, link, models_run, read_policy, strip  # noqa: E402

# Charon options that assume nothing (outside of type --opaque and stdlib --include, handled apart).
SOUND_CHARON_PREFIXES = (
    "--opaque=",
    "--include=",
    "--hide-traits=",
    "--dissolve-traits=",
    "--remove-unused-clauses-of=",
    "--duplicate-defaulted-methods",
    "--monomorphize-mut",
    "--keep-called-closures",
    "--mir=",
)
STD_PREFIXES = ("core::", "alloc::", "std::")


def parse_model_path(file):
    """If `file` is a rewritten model path `/models/<crate>/<rel>`, return (crate, rel)."""
    if file.startswith("/models/"):
        rest = file[len("/models/"):]
        crate, _, rel = rest.partition("/")
        if crate and rel:
            return crate, rel
    return None


def pattern_to_regex(pattern):
    """Turn a Charon/Aeneas name pattern (`_`, `*`, `{impl ...}`) into a regex on Rust paths."""
    regex = []
    for part in pattern_elements(pattern):
        if part == "*":
            regex.append(".*")
            break
        if part == "_" or part.startswith("{"):
            regex.append(r"[^:]+(?:\{[^}]*\})?")
        else:
            regex.append(re.escape(part.split("<")[0]) + r"(?:<[^>]*>)?")
    return re.compile("^" + "::".join(regex) + "(?:::|$)")


def match_external_pattern(field, rust_doc, patterns):
    """Match an Aeneas Externals field name (or its doc Rust path) to a -abstract-externals pattern."""
    if rust_doc:
        stripped = "::".join(strip(rust_doc))
        for pat in patterns:
            if pattern_to_regex(pat).match(stripped):
                return pat
    field_tokens = [t.lower() for t in re.split(r"[^A-Za-z0-9]+", field) if t and not t.isdigit()]
    best = None
    best_score = 0
    for pat in patterns:
        pat_tokens = [t.lower() for t in re.split(r"[^A-Za-z0-9]+", pat) if t and t != "_"]
        if not pat_tokens:
            continue
        if pat_tokens[-1] not in field_tokens:
            continue
        score = sum(1 for t in pat_tokens if t in field_tokens)
        if score > best_score:
            best_score = score
            best = pat
    return best


def extract_toml_comments(config_path):
    """Extract `#` comment blocks immediately above option strings in lawful.toml."""
    if not config_path or not Path(config_path).is_file():
        return {}
    lines = Path(config_path).read_text().splitlines()
    comments = {}
    block = []
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("#"):
            block.append(stripped.lstrip("#").strip())
            continue
        if stripped:
            for quoted in re.findall(r'"([^"]+)"', stripped):
                if block and quoted not in comments:
                    comments[quoted] = " ".join(block)
            if stripped.startswith("[") or not stripped.startswith(("aeneas", "charon")):
                block = []
        else:
            block = []
    return comments


def parse_audit_tsv(path, module):
    """Parse tagged rows from #law_audit / #lawful_impl_audit."""
    items = collections.OrderedDict()

    def ensure(name):
        if name not in items:
            items[name] = {
                "fns": {},
                "types": set(),
                "fn_order": [],
                "assumed_traits": [],
                "externals": [],
                "opaque_types": [],
                "opaque_fns": [],
            }
        return items[name]

    for raw in Path(path).read_text().splitlines():
        fields = raw.split("\t")
        if not fields:
            continue
        tag = fields[0]
        if tag in ("fn", "type") and len(fields) == 8:
            _, item, lean, rust, file, lo, hi, calls = fields
            rec = ensure(item)
            if tag == "type":
                rec["types"].add(lean)
            if lean not in rec["fns"]:
                rec["fn_order"].append(lean)
            rec["fns"][lean] = (rust, file, int(lo), int(hi), calls.split())
        elif tag == "assumed_trait" and len(fields) == 8:
            _, item, trait, trait_law, rust, file, lo, hi = fields
            ensure(item)["assumed_traits"].append({
                "trait": trait,
                "trait_law": trait_law,
                "rust": rust,
                "file": repo_path(module, file) if file else None,
                "lo": int(lo),
                "hi": int(hi),
            })
        elif tag == "external" and len(fields) == 5:
            _, item, ext_struct, field, rust = fields
            ensure(item)["externals"].append({
                "struct": ext_struct,
                "field": field,
                "rust": rust,
            })
        elif tag in ("opaque_type", "opaque_fn") and len(fields) == 7:
            _, item, lean, rust, file, lo, hi = fields
            key = "opaque_types" if tag == "opaque_type" else "opaque_fns"
            ensure(item)[key].append({
                "lean": lean,
                "rust": rust,
                "file": file,
                "lo": int(lo),
                "hi": int(hi),
            })
    return items


def classify_options(entry):
    """Classify package/part Charon and Aeneas options into assuming vs non-assuming."""
    assumptions = []
    explicit_opaque = []
    abstract_externals = []

    if entry.get("silence_tracing"):
        assumptions.append({
            "kind": "silence-tracing",
            "option": "silence-tracing = true",
            "assumption": "logging, and computing what is logged, changes nothing that a law observes",
        })

    for opt in entry.get("charon", []):
        if opt.startswith("--opaque="):
            explicit_opaque.append(opt.split("=", 1)[1])
        elif opt.startswith("--inline="):
            pat = opt.split("=", 1)[1]
            note = ("implementations that override a provided trait method do the same; "
                    "for stdlib items, specializations match the generic body")
            assumptions.append({"kind": "charon-inline", "option": opt, "pattern": pat, "assumption": note})
        elif opt.startswith("--inline-mut=") or opt == "--inline-mut-closures":
            pat = opt.split("=", 1)[1] if "=" in opt else ""
            if not pat or pat.startswith(STD_PREFIXES):
                assumptions.append({
                    "kind": "charon-inline-mut",
                    "option": opt,
                    "pattern": pat,
                    "assumption": "for stdlib items, specializations match the generic body",
                })
        elif opt.startswith("--include="):
            pat = opt.split("=", 1)[1]
            if pat.startswith(STD_PREFIXES):
                assumptions.append({
                    "kind": "charon-std-include",
                    "option": opt,
                    "pattern": pat,
                    "assumption": "specializations of this standard-library item match its generic body",
                })
        elif not any(opt.startswith(p) for p in SOUND_CHARON_PREFIXES):
            assumptions.append({
                "kind": "charon-other",
                "option": opt,
                "assumption": "unclassified Charon option (audit manually)",
            })

    aeneas = entry.get("aeneas", [])
    i = 0
    while i < len(aeneas):
        opt = aeneas[i]
        if opt == "-abstract-externals" and i + 1 < len(aeneas):
            abstract_externals.append(aeneas[i + 1])
            i += 2
        else:
            assumptions.append({
                "kind": "aeneas-other",
                "option": opt,
                "assumption": "unclassified Aeneas option (audit manually)",
            })
            i += 1

    return assumptions, explicit_opaque, abstract_externals


def llbc_info(llbc_path):
    """Extract LazyLock/OnceLock globals and opaque type names from a Charon .llbc file."""
    if not llbc_path or not Path(llbc_path).is_file():
        return [], set()
    try:
        crate = json.loads(Path(llbc_path).read_bytes()).get("translated", {})
    except (OSError, json.JSONDecodeError):
        return [], set()

    def path_of(name):
        return "::".join(e["Ident"][0] if "Ident" in e else "{}" for e in name)

    types = {t["def_id"]: t for t in crate.get("type_decls", []) if t}
    lazy_type_ids = set()
    opaque_types = set()
    for tid, t in types.items():
        p = path_of(t["item_meta"]["name"])
        if p.endswith("::LazyLock") or p.endswith("::OnceLock"):
            lazy_type_ids.add(tid)
        if t.get("kind") == "Opaque":
            opaque_types.add(p)

    lazy_globals = []
    for g in crate.get("global_decls", []):
        if not g:
            continue
        ty = g.get("ty", {})
        if isinstance(ty, dict) and "Value" in ty:
            ty = ty["Value"][1]
        if isinstance(ty, dict) and "Adt" in ty and ty["Adt"].get("id") in lazy_type_ids:
            lazy_globals.append(path_of(g["item_meta"]["name"]))
    return sorted(set(lazy_globals)), opaque_types


def load_drops(drops_path):
    """The verdicts of cargo lawful on the drops of an entry: none if the file is missing or
    unreadable."""
    if not drops_path or not Path(drops_path).is_file():
        return {"verified": [], "kept": []}
    try:
        return json.loads(Path(drops_path).read_text())
    except (OSError, json.JSONDecodeError):
        return {"verified": [], "kept": []}


def build_public_links(manifest, all_law_traces):
    """Compute Link to production per (module, law) using coverage/public.py's rules."""
    rustdoc_paths = manifest.get("rustdoc", [])
    if not rustdoc_paths:
        return {}
    public = {}
    for p in rustdoc_paths:
        if not Path(p).is_file():
            continue
        doc = json.load(open(p))
        public[doc["index"][str(doc["root"])]["name"]] = PublicCrate(doc)
    if not public:
        return {}

    config_path = manifest.get("config_path")
    exceptions, refinements, models = (
        read_policy(config_path) if config_path and Path(config_path).is_file() else ({}, [], {})
    )

    laws = {}
    for (module, law), rec in all_law_traces.items():
        reached = {}
        root_lean = None
        for lean in rec["fn_order"]:
            rust, file, lo, hi, calls = rec["fns"][lean]
            rp = repo_path(module, file)
            reached[lean] = (rust, rp, lo, hi, calls)
            if root_lean is None and rust.endswith(f"::laws::{law}") and rp and is_lawful(rp):
                root_lean = lean
        if root_lean is None and rec["fn_order"]:
            root_lean = rec["fn_order"][0]
        if root_lean is not None:
            laws[(module, law)] = (reached[root_lean][1], root_lean, reached)

    direct_public = {}
    for key, (_, root_lean, reached) in laws.items():
        found = set()
        for fn in frontier(root_lean, reached):
            file = fn[1]
            if file is None:
                continue
            crate = crate_of(file)
            if crate in public:
                display = public[crate].find(fn)
                if display:
                    found.add(display)
        direct_public[key] = found

    bridges = collections.defaultdict(lambda: collections.defaultdict(list))
    for module, ref_law, model_fn, pub_display in refinements:
        if (module, ref_law) in laws and pub_display in direct_public.get((module, ref_law), ()):
            reached_rust = {"::".join(strip(f[0])) for f in laws[(module, ref_law)][2].values()}
            if model_fn in reached_rust:
                bridges[module][model_fn].append((pub_display, ref_law))

    known = {}
    for module in {m for m, _ in laws}:
        listed = {model: stands for (m, model), stands in models.items() if m == module}
        known[module] = {model: True for model in bridges[module]}
        known[module].update({model: False for model, stands in listed.items() if stands != "helper"})

    out = {}
    for (module, law), (_, root_lean, reached) in laws.items():
        direct = direct_public[(module, law)]
        proved, unlinked = collections.defaultdict(set), set()
        for model in models_run(root_lean, reached, known.get(module, {})):
            if model in bridges[module]:
                for pub_display, ref_law in bridges[module][model]:
                    if pub_display not in direct:
                        proved[pub_display].add(ref_law)
            else:
                unlinked.add(model)
        reason = exceptions.get((module, law))
        out[(module, law)] = link(direct, proved, unlinked, reason)
    return out


def load_derived(path):
    """The options that cargo lawful derived, by entry, from derived.json: none if it is missing
    or unreadable."""
    if not path or not Path(path).is_file():
        return {}
    try:
        return json.loads(Path(path).read_text()).get("packages", {})
    except (OSError, json.JSONDecodeError):
        return {}


def model_sources_of(manifest):
    """Each modeled crate, by the name of its crate in Rust paths: its name, the directory of its
    model and its versions."""
    return {crate.replace("-", "_"): {"crate": crate, "source": src["source"],
                                      "versions": src.get("versions", {}).get(crate, {})}
            for src in manifest.get("models", []) for crate in src.get("crates", [])}


def parse_traces(manifest):
    """The traces of every entry, by (entry, kind, module), and those of the laws by (module, law)."""
    parsed, laws = {}, {}
    for pkg in manifest["packages"]:
        for entry in pkg["entries"]:
            for tr in entry["traces"]:
                items = parse_audit_tsv(tr["path"], tr["module"])
                parsed[(entry["entry"], tr["kind"], tr["module"])] = items
                if tr["kind"] == "law":
                    for law_name, rec in items.items():
                        laws[(tr["module"], law_name)] = rec
    return parsed, laws


def sorted_functions(files):
    """The functions of each file, by file and by line."""
    return [{"file": f, "functions": sorted(fns, key=lambda x: (x["lo"], x["rust"]))}
            for f, fns in sorted(files.items())]


class Checklist:
    """What an auditor of one package reads once, whichever law reaches it: the lawful files, the
    models, the abstracted externals, the opaque types, the verified drops, the lazy statics and
    the assumptions of the options."""

    def __init__(self):
        self.lawful = collections.defaultdict(set)
        self.models = collections.defaultdict(lambda: collections.defaultdict(set))
        self.externals = collections.defaultdict(lambda: {"pattern": None, "comment": None, "laws": set()})
        self.opaque, self.drops, self.lazy = {}, {}, set()
        self.assumptions, self.seen = [], set()

    def entry(self, name, assumptions, drops, lazy):
        """Note what holds of a whole entry."""
        for a in assumptions:
            if (name, a["option"]) not in self.seen:
                self.seen.add((name, a["option"]))
                self.assumptions.append({**a, "entry": name})
        for d in drops.get("verified", []):
            self.drops[d["type"]] = {"type": d["type"], "dropped_params": d.get("dropped_params", []),
                                     "entry": name}
        self.lazy.update(lazy)

    def summary(self, model_sources):
        """The checklist as the report gives it."""
        return {
            "lawful_files_by_role": {r: sorted(self.lawful[r]) for r in ROLES if self.lawful[r]},
            "model_crates": [
                {"crate": model_sources.get(mc, {}).get("crate", mc),
                 "source": model_sources.get(mc, {}).get("source"),
                 "versions": model_sources.get(mc, {}).get("versions", {}),
                 "files": {f: sorted(fns) for f, fns in sorted(fmap.items())}}
                for mc, fmap in sorted(self.models.items())],
            "abstract_externals": [
                {"key": k, "pattern": v["pattern"], "comment": v["comment"], "laws": sorted(v["laws"])}
                for k, v in sorted(self.externals.items())],
            "opaque_types": [
                {"rust": v["rust"], "lean": v["lean"], "source": v["source"], "laws": sorted(v["laws"])}
                for _, v in sorted(self.opaque.items())],
            "verified_drops": [self.drops[k] for k in sorted(self.drops)],
            "lazy_globals": sorted(self.lazy),
            "package_assumptions": self.assumptions,
        }


def short(text):
    """A Rust type or trait as its last names: without the modules of its paths, and without its
    generic arguments."""
    out, depth = "", 0
    for c in text:
        depth += c == "<"
        if not depth:
            out += c
        depth -= c == ">"
    return re.sub(r"(?:\w+::)+", "", out)


def describe(rust, is_type):
    """What a reached definition is, and the name the report shows for it: a function by its
    name (a closure with the function it is in), a type as `type T`, and a trait implementation,
    whose path ends with the implementation, as `impl Trait for T`."""
    elements = pattern_elements(rust)
    last = elements[-1]
    if last.startswith("{impl ") and last.endswith("}"):
        return "impl", short(last[1:-1])
    if is_type:
        return "type", "type " + short(last)
    if last.startswith("{") and len(elements) > 1:
        return "fn", f"{short(elements[-2])}::{last}"
    return "fn", short(last)


def reached_code(module, rec, checklist):
    """Sort the functions that an item reaches by where they are: lawful code by role and file,
    models by crate and file, and the lines of each kind, with where the item itself is."""
    lawful = collections.defaultdict(lambda: collections.defaultdict(list))
    models = collections.defaultdict(lambda: collections.defaultdict(list))
    lines = collections.defaultdict(lambda: collections.defaultdict(set))
    item_file, item_lines = None, None
    for lean in rec["fn_order"]:
        rust, file, lo, hi, _ = rec["fns"][lean]
        if item_file is None and file:
            item_file, item_lines = repo_path(module, file) or file, [lo, hi]
        kind, name = describe(rust, lean in rec["types"])
        function = {"rust": rust, "kind": kind, "name": name, "lo": lo, "hi": hi}
        span = range(lo, hi + 1)
        if model_hit := parse_model_path(file):
            mcrate, mfile = model_hit
            models[mcrate][mfile].append(function)
            checklist.models[mcrate][mfile].add(rust)
            lines["models"][f"{mcrate}/{mfile}"].update(span)
            continue
        rp = repo_path(module, file)
        if rp is None:
            lines["outside"][file].update(span)
        elif is_lawful(rp):
            r = role(rp)
            lawful[r][rp].append(function)
            checklist.lawful[r].add(rp)
            lines[r][rp].update(span)
        else:
            lines["production"][rp].update(span)
    return lawful, models, lines, item_file, item_lines


def line_counts(lines):
    """How many lines of lawful code (by role), of production and of models an item reaches."""
    by_role = {r: sum(len(s) for s in lines[r].values()) for r in ROLES}
    production = sum(len(s) for s in lines["production"].values())
    lawful = sum(by_role.values())
    total = lawful + production
    return {
        "lawful_lines": lawful,
        "production_lines": production,
        "model_crate_lines": sum(len(s) for s in lines["models"].values()),
        "lawful_percent": round(100.0 * lawful / total, 1) if total else 0.0,
        "by_role": by_role,
    }


def externals_used(item_name, rec, patterns, comments, checklist):
    """The abstracted externals that an item uses, each with the -abstract-externals pattern that
    names it and the comment of lawful.toml on that pattern."""
    used = []
    for ext in rec["externals"]:
        pat = match_external_pattern(ext["field"], ext["rust"], patterns)
        comment = comments.get(pat) if pat else None
        used.append({"field": ext["field"], "rust": ext["rust"] or None, "pattern": pat,
                     "comment": comment})
        noted = checklist.externals[pat or ext["field"]]
        noted["pattern"] = pat
        if comment:
            noted["comment"] = comment
        noted["laws"].add(item_name)
    return used


def opaque_types_used(item_name, rec, explicit, derived, checklist):
    """The opaque types that an item reaches, each with what made it opaque: an option of
    lawful.toml, a derived option, or that it is external."""
    used = []
    for ot in rec["opaque_types"]:
        target = "::".join(strip(ot["rust"])) if ot["rust"] else ot["lean"]
        if any(rx.match(target) for rx in explicit):
            src = "explicit (lawful.toml)"
        elif any(rx.match(target) for rx in derived):
            src = "derived (derived.json)"
        else:
            src = "external"
        found = {"rust": ot["rust"] or None, "lean": ot["lean"], "source": src}
        used.append(found)
        checklist.opaque.setdefault(ot["rust"] or ot["lean"], {**found, "laws": set()})["laws"].add(item_name)
    return used


def analyze_entry(entry, context, checklist):
    """The report of each law and trait law of one entry (a package or a part of one)."""
    comments, derived_data, model_sources, parsed_traces, links = context
    entry_name = entry["entry"]
    pkg_assumptions, explicit_opaque, abstract_externals = classify_options(entry)
    derived_opaque = [o.split("=", 1)[1] for o in derived_data.get(entry_name, [])
                      if o.startswith("--opaque=")]
    explicit_re = [pattern_to_regex(p) for p in explicit_opaque]
    derived_re = [pattern_to_regex(p) for p in derived_opaque]
    lazy_globals, _ = llbc_info(entry.get("llbc"))
    drops_data = load_drops(entry.get("drops"))
    checklist.entry(entry_name, pkg_assumptions, drops_data, lazy_globals)
    laws = []
    for tr in entry["traces"]:
        for item_name, rec in parsed_traces[(entry_name, tr["kind"], tr["module"])].items():
            lawful, models, lines, item_file, item_lines = reached_code(tr["module"], rec, checklist)
            unknown = {"source": None, "versions": {}}
            laws.append({
                "name": item_name,
                "kind": tr["kind"],
                "module": tr["module"],
                "entry": entry_name,
                "file": item_file,
                "lines": item_lines,
                "link_to_production": links.get((tr["module"], item_name), "") if tr["kind"] == "law" else "",
                "counts": line_counts(lines),
                "assumed_traits": rec["assumed_traits"],
                "lawful_code": {r: sorted_functions(lawful[r]) for r in ROLES if lawful[r]},
                "model_crates": [
                    {"crate": model_sources.get(mcrate, {"crate": mcrate})["crate"],
                     "source": model_sources.get(mcrate, unknown)["source"],
                     "versions": model_sources.get(mcrate, unknown)["versions"],
                     "files": sorted_functions(files)}
                    for mcrate, files in sorted(models.items())],
                "abstract_externals": externals_used(item_name, rec, abstract_externals, comments, checklist),
                "opaque_types": opaque_types_used(item_name, rec, explicit_re, derived_re, checklist),
                "opaque_fns_count": len(rec["opaque_fns"]),
                "verified_drops": drops_data.get("verified", []),
                "lazy_globals": lazy_globals,
                "package_assumptions": pkg_assumptions,
            })
    return laws


def analyze(manifest):
    """Produce the structured audit report dictionary from the input manifest."""
    model_sources = model_sources_of(manifest)
    parsed_traces, law_traces = parse_traces(manifest)
    context = (extract_toml_comments(manifest.get("config_path")), load_derived(manifest.get("derived_path")),
               model_sources, parsed_traces, build_public_links(manifest, law_traces))
    packages = []
    for pkg in manifest["packages"]:
        checklist = Checklist()
        laws = [law for entry in pkg["entries"] for law in analyze_entry(entry, context, checklist)]
        packages.append({
            "package": pkg["package"],
            "crate": pkg["crate"],
            "entries": [e["entry"] for e in pkg["entries"]],
            "summary": {"laws_count": len(laws), **checklist.summary(model_sources)},
            "laws": laws,
        })
    return {
        "schema_version": 1,
        "metadata": {
            "git_rev": manifest.get("git_rev"),
            "proved": bool(manifest.get("proved")),
            "cargo_lawful_version": manifest.get("cargo_lawful_version"),
            "release": manifest.get("release"),
            "lean_models": manifest.get("lean_models"),
            "lint_diff_baseline": manifest.get("lint_diff_baseline"),
            "models": manifest.get("models", []),
        },
        "packages": packages,
    }


def code(items):
    """The items as inline code, separated by commas."""
    return ", ".join(f"`{item}`" for item in items)


def render_header(report):
    """The title, and what every crate of the report shares: the tools and the models."""
    meta = report["metadata"]
    out = [f"# Lawful Audit Report: {', '.join(p['package'] for p in report['packages'])}", "",
           "## Shared Trusted Computing Base", "",
           f"- **Proved (current proofs):** {'yes' if meta['proved'] else 'no (extracted only)'}"]
    if meta.get("git_rev"):
        out.append(f"- **Workspace revision:** `{meta['git_rev']}`")
    out.append(f"- **cargo-lawful:** `{meta['cargo_lawful_version']}`")
    out.append(f"- **Charon / Aeneas release:** `{meta['release']}`")
    if meta.get("lint_diff_baseline"):
        out.append(f"- **Production diff baseline:** `{meta['lint_diff_baseline']}`")
    if meta.get("lean_models"):
        out.append(f"- **Lean models:** `{meta['lean_models']}`")
    if meta.get("models"):
        out.append("- **Rust crate models:**")
        for m in meta["models"]:
            out.append(f"  - {m['source']}: {code(m.get('crates', [])) or '(none)'}")
    return out + [""]


def render_table(laws):
    """One row per law: its link to production and how much it depends on."""
    out = ["| Law | Link to production | Lawful % | Model crates | `-abstract-externals` | Opaque types |",
           "| --- | --- | ---: | --- | ---: | ---: |"]
    for law in laws:
        label = f"`{law['name']}`" + (" _(trait law)_" if law["kind"] == "trait_law" else "")
        c = law["counts"]
        pct = f"{c['lawful_percent']:.1f}% ({c['lawful_lines']}/{c['lawful_lines'] + c['production_lines']})"
        out.append(f"| {label} | {law['link_to_production'] or '—'} | {pct} | "
                   f"{code(m['crate'] for m in law['model_crates']) or '—'} | "
                   f"{len(law['abstract_externals'])} | {len(law['opaque_types'])} |")
    return out + [""]


def render_checklist(s):
    """What to audit once for the package, each kind under its heading, when there is any."""
    sections = [
        ("**Trusted `lawful/` files:**",
         [f"- **{r}**: " + code(files) for r, files in s["lawful_files_by_role"].items()]),
        ("**Third-party crate models (`[[models]]`):**",
         [f"- `{m['crate']}`{' (' + m['source'] + ')' if m.get('source') else ''}: " + code(m["files"])
          for m in s["model_crates"]]),
        ("**`-abstract-externals` used by laws:**",
         [f"- `{ext['key']}` (laws: {code(ext['laws'])})"
          + (f" — {ext['comment']}" if ext.get("comment") else "") for ext in s["abstract_externals"]]),
        ("**Reachable opaque types (pure-drop assumption):**",
         [f"- `{ot['rust'] or ot['lean']}` [{ot['source']}] (laws: {code(ot['laws'])})"
          for ot in s["opaque_types"]]),
        ("**Verified pure drops (`drops.py` -> `-assume-pure-drop`):**",
         [f"- `{d['type']}` ({d['entry']})" for d in s["verified_drops"]]),
        ("**`LazyLock` / `OnceLock` statics (assumed deterministic and effect-free):**",
         [f"- `{g}`" for g in s["lazy_globals"]]),
        ("**Package/part-level tooling assumptions (`lawful.toml`):**",
         [f"- `{a['option']}` ({a['entry']}): {a['assumption']}" for a in s["package_assumptions"]]),
    ]
    out = ["### Audit Checklist", ""]
    for heading, items in sections:
        if items:
            out += [heading, *items, ""]
    return out


def render_functions(prefix, files):
    """One line per file, with what the law reaches there (functions, types and trait
    implementations) and their lines."""
    return [f"  - {prefix}`{f['file']}`: "
            + ", ".join(f"`{fn['name']}` ({fn['lo']}-{fn['hi']})" for fn in f["functions"])
            for f in files]


def render_law(law):
    """What one law depends on that no proof checks."""
    loc = (f" (`{law['file']}:{law['lines'][0]}-{law['lines'][1]}`)"
           if law.get("file") and law.get("lines") else "")
    out = [f"#### `{law['name']}`{loc}", ""]
    if law["link_to_production"]:
        out.append(f"- **Link to production:** {law['link_to_production']}")
    c = law["counts"]
    out.append(f"- **Lines:** {c['lawful_lines']} lawful ({c['lawful_percent']:.1f}%), "
               f"{c['production_lines']} production, {c['model_crate_lines']} model-crate")
    if law["assumed_traits"]:
        out.append("- **Assumed traits:**")
        for at in law["assumed_traits"]:
            at_loc = f" (`{at['file']}:{at['lo']}-{at['hi']}`)" if at.get("file") else ""
            out.append(f"  - `{at['trait']}::{at['trait_law']}`{at_loc}")
    if law["lawful_code"]:
        out.append("- **Trusted `lawful/` code:**")
        for r, files in law["lawful_code"].items():
            out += render_functions(f"[{r}] ", files)
    if law["model_crates"]:
        out.append("- **Third-party crate models:**")
        for mc in law["model_crates"]:
            out += render_functions(f"`{mc['crate']}` / ", mc["files"])
    if law["abstract_externals"]:
        out.append("- **`-abstract-externals` used:**")
        for ext in law["abstract_externals"]:
            label = f"`{ext['pattern']}`" if ext.get("pattern") else f"`{ext['field']}`"
            out.append(f"  - {label}" + (f" (field `{ext['field']}`)" if ext.get("pattern") else ""))
    if law["opaque_types"]:
        out.append("- **Reachable opaque types:**")
        out += [f"  - `{ot['rust'] or ot['lean']}` [{ot['source']}]" for ot in law["opaque_types"]]
    if law["package_assumptions"]:
        out.append("- **Package/part-level assumptions:** " + code(a["option"] for a in law["package_assumptions"]))
    return out + [""]


def render_markdown(report):
    """Render the audit report dictionary as Markdown."""
    out = render_header(report)
    for pkg in report["packages"]:
        out += [f"## Crate `{pkg['package']}`", ""]
        if not pkg["laws"]:
            out += ["_No laws or lawful trait implementations found._", ""]
            continue
        out += render_table(pkg["laws"]) + render_checklist(pkg["summary"])
        out += ["### Per-Law Trusted Dependencies", ""]
        for law in pkg["laws"]:
            out += render_law(law)
    return "\n".join(out).rstrip() + "\n"


def render_pdf(report, output):
    """Typeset the report as a PDF with Typst, from the template report.typ beside this script,
    which reads the report as JSON."""
    typst = shutil.which("typst")
    if not typst:
        sys.exit("audit: --format pdf needs Typst on PATH (https://github.com/typst/typst); "
                 "the formats md and json need nothing")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "report.json").write_text(json.dumps(report))
        shutil.copyfile(Path(__file__).with_name("report.typ"), work / "report.typ")
        done = subprocess.run([typst, "compile", "--root", work, "--input", "data=report.json",
                               work / "report.typ", work / "report.pdf"], capture_output=True, text=True)
        if done.returncode:
            sys.exit("audit: typst failed:\n" + done.stderr)
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / "report.pdf", output)


def main():
    """Read the manifest, and write the report in the format asked for."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", required=True, help="JSON manifest written by cargo lawful audit")
    parser.add_argument("--format", choices=["md", "json", "pdf"], default="md")
    parser.add_argument("-o", "--output", help="write report here instead of stdout")
    args = parser.parse_args()

    manifest = json.loads(Path(args.input).read_text())
    report = analyze(manifest)
    if args.format == "pdf":
        if not args.output:
            parser.error("--format pdf needs --output")
        render_pdf(report, Path(args.output))
        return 0
    rendered = json.dumps(report, indent=2) + "\n" if args.format == "json" else render_markdown(report)
    if args.output:
        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered)
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main())
