#!/usr/bin/env python3
"""Export a trusted-code audit report for one or more crates from cargo lawful's extraction.

Inputs:
  --input    JSON manifest written by `cargo lawful audit`
  --format   md (default) or json
  --output   output file path (default: stdout)
"""

import argparse
import collections
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT_DIR / "coverage"))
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
    parts = []
    depth, current, i = 0, "", 0
    while i < len(pattern):
        c = pattern[i]
        if depth == 0 and pattern.startswith("::", i):
            parts.append(current)
            current, i = "", i + 2
            continue
        depth += (c in "{<([") - (c in "}>)]" and not pattern.endswith("->", 0, i + 1))
        current += c
        i += 1
    parts.append(current)
    regex = []
    for part in parts:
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
        if tag == "fn" and len(fields) == 8:
            _, item, lean, rust, file, lo, hi, calls = fields
            rec = ensure(item)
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


def analyze(manifest):
    """Produce the structured audit report dictionary from the input manifest."""
    comments = extract_toml_comments(manifest.get("config_path"))
    derived_data = {}
    derived_path = manifest.get("derived_path")
    if derived_path and Path(derived_path).is_file():
        try:
            derived_data = json.loads(Path(derived_path).read_text()).get("packages", {})
        except (OSError, json.JSONDecodeError):
            derived_data = {}

    model_sources = {}
    for src in manifest.get("models", []):
        for crate in src.get("crates", []):
            model_sources[crate.replace("-", "_")] = {
                "crate": crate,
                "source": src["source"],
                "versions": src.get("versions", {}).get(crate, {}),
            }

    parsed_traces = {}
    all_law_traces = {}
    for pkg in manifest["packages"]:
        for entry in pkg["entries"]:
            for tr in entry["traces"]:
                items = parse_audit_tsv(tr["path"], tr["module"])
                parsed_traces[(entry["entry"], tr["kind"], tr["module"])] = items
                if tr["kind"] == "law":
                    for law_name, rec in items.items():
                        all_law_traces[(tr["module"], law_name)] = rec

    links = build_public_links(manifest, all_law_traces)

    packages_out = []
    for pkg in manifest["packages"]:
        laws_out = []
        checklist_lawful = collections.defaultdict(set)
        checklist_models = collections.defaultdict(lambda: collections.defaultdict(set))
        checklist_externals = collections.defaultdict(
            lambda: {"pattern": None, "comment": None, "laws": set()}
        )
        checklist_opaque = {}
        checklist_drops = {}
        checklist_lazy = set()
        checklist_pkg_assumptions = []
        seen_pkg_assumptions = set()

        for entry in pkg["entries"]:
            entry_name = entry["entry"]
            pkg_assumptions, explicit_opaque, abstract_externals = classify_options(entry)
            derived_opts = derived_data.get(entry_name, [])
            derived_opaque = [o.split("=", 1)[1] for o in derived_opts if o.startswith("--opaque=")]
            explicit_re = [pattern_to_regex(p) for p in explicit_opaque]
            derived_re = [pattern_to_regex(p) for p in derived_opaque]
            lazy_globals, _ = llbc_info(entry.get("llbc"))
            drops_data = load_drops(entry.get("drops"))

            for a in pkg_assumptions:
                key = (entry_name, a["option"])
                if key not in seen_pkg_assumptions:
                    seen_pkg_assumptions.add(key)
                    checklist_pkg_assumptions.append({**a, "entry": entry_name})
            for d in drops_data.get("verified", []):
                checklist_drops[d["type"]] = {
                    "type": d["type"],
                    "dropped_params": d.get("dropped_params", []),
                    "entry": entry_name,
                }
            checklist_lazy.update(lazy_globals)

            for tr in entry["traces"]:
                items = parsed_traces[(entry_name, tr["kind"], tr["module"])]
                for item_name, rec in items.items():
                    lawful_by_role = collections.defaultdict(lambda: collections.defaultdict(list))
                    model_by_crate = collections.defaultdict(lambda: collections.defaultdict(list))
                    line_sets = collections.defaultdict(lambda: collections.defaultdict(set))
                    item_file, item_lines = None, None

                    for lean in rec["fn_order"]:
                        rust, file, lo, hi, _ = rec["fns"][lean]
                        if item_file is None and file:
                            item_file = repo_path(tr["module"], file) or file
                            item_lines = [lo, hi]
                        model_hit = parse_model_path(file)
                        if model_hit:
                            mcrate, mfile = model_hit
                            model_by_crate[mcrate][mfile].append({"rust": rust, "lo": lo, "hi": hi})
                            checklist_models[mcrate][mfile].add(rust)
                            line_sets["models"][f"{mcrate}/{mfile}"].update(range(lo, hi + 1))
                            continue
                        rp = repo_path(tr["module"], file)
                        if rp is None:
                            line_sets["outside"][file].update(range(lo, hi + 1))
                        elif is_lawful(rp):
                            r = role(rp)
                            lawful_by_role[r][rp].append({"rust": rust, "lo": lo, "hi": hi})
                            checklist_lawful[r].add(rp)
                            line_sets[r][rp].update(range(lo, hi + 1))
                        else:
                            line_sets["production"][rp].update(range(lo, hi + 1))

                    role_counts = {r: sum(len(s) for s in line_sets[r].values()) for r in ROLES}
                    prod_lines = sum(len(s) for s in line_sets["production"].values())
                    model_lines = sum(len(s) for s in line_sets["models"].values())
                    lawful_lines = sum(role_counts.values())
                    total_repo = lawful_lines + prod_lines
                    lawful_pct = round(100.0 * lawful_lines / total_repo, 1) if total_repo else 0.0

                    externals_used = []
                    for ext in rec["externals"]:
                        pat = match_external_pattern(ext["field"], ext["rust"], abstract_externals)
                        comment = comments.get(pat) if pat else None
                        externals_used.append({
                            "field": ext["field"],
                            "rust": ext["rust"] or None,
                            "pattern": pat,
                            "comment": comment,
                        })
                        ck = pat or ext["field"]
                        checklist_externals[ck]["pattern"] = pat
                        if comment:
                            checklist_externals[ck]["comment"] = comment
                        checklist_externals[ck]["laws"].add(item_name)

                    opaque_types_used = []
                    for ot in rec["opaque_types"]:
                        target = "::".join(strip(ot["rust"])) if ot["rust"] else ot["lean"]
                        if any(rx.match(target) for rx in explicit_re):
                            src = "explicit (lawful.toml)"
                        elif any(rx.match(target) for rx in derived_re):
                            src = "derived (derived.json)"
                        else:
                            src = "external"
                        opaque_types_used.append({
                            "rust": ot["rust"] or None,
                            "lean": ot["lean"],
                            "source": src,
                        })
                        ok = ot["rust"] or ot["lean"]
                        if ok not in checklist_opaque:
                            checklist_opaque[ok] = {
                                "rust": ot["rust"] or None,
                                "lean": ot["lean"],
                                "source": src,
                                "laws": set(),
                            }
                        checklist_opaque[ok]["laws"].add(item_name)

                    lawful_code = {}
                    for r in ROLES:
                        if lawful_by_role[r]:
                            lawful_code[r] = [
                                {"file": f, "functions": sorted(fns, key=lambda x: (x["lo"], x["rust"]))}
                                for f, fns in sorted(lawful_by_role[r].items())
                            ]

                    model_crates_used = []
                    for mcrate, files_map in sorted(model_by_crate.items()):
                        meta = model_sources.get(mcrate, {"crate": mcrate, "source": None, "versions": {}})
                        model_crates_used.append({
                            "crate": meta["crate"],
                            "source": meta["source"],
                            "versions": meta["versions"],
                            "files": [
                                {"file": f, "functions": sorted(fns, key=lambda x: (x["lo"], x["rust"]))}
                                for f, fns in sorted(files_map.items())
                            ],
                        })

                    laws_out.append({
                        "name": item_name,
                        "kind": tr["kind"],
                        "module": tr["module"],
                        "entry": entry_name,
                        "file": item_file,
                        "lines": item_lines,
                        "link_to_production": links.get((tr["module"], item_name), "") if tr["kind"] == "law" else "",
                        "counts": {
                            "lawful_lines": lawful_lines,
                            "production_lines": prod_lines,
                            "model_crate_lines": model_lines,
                            "lawful_percent": lawful_pct,
                            "by_role": role_counts,
                        },
                        "assumed_traits": rec["assumed_traits"],
                        "lawful_code": lawful_code,
                        "model_crates": model_crates_used,
                        "abstract_externals": externals_used,
                        "opaque_types": opaque_types_used,
                        "opaque_fns_count": len(rec["opaque_fns"]),
                        "verified_drops": drops_data.get("verified", []),
                        "lazy_globals": lazy_globals,
                        "package_assumptions": pkg_assumptions,
                    })

        packages_out.append({
            "package": pkg["package"],
            "crate": pkg["crate"],
            "entries": [e["entry"] for e in pkg["entries"]],
            "summary": {
                "laws_count": len(laws_out),
                "lawful_files_by_role": {r: sorted(checklist_lawful[r]) for r in ROLES if checklist_lawful[r]},
                "model_crates": [
                    {
                        "crate": model_sources.get(mc, {}).get("crate", mc),
                        "source": model_sources.get(mc, {}).get("source"),
                        "versions": model_sources.get(mc, {}).get("versions", {}),
                        "files": {f: sorted(fns) for f, fns in sorted(fmap.items())},
                    }
                    for mc, fmap in sorted(checklist_models.items())
                ],
                "abstract_externals": [
                    {
                        "key": k,
                        "pattern": v["pattern"],
                        "comment": v["comment"],
                        "laws": sorted(v["laws"]),
                    }
                    for k, v in sorted(checklist_externals.items())
                ],
                "opaque_types": [
                    {
                        "rust": v["rust"],
                        "lean": v["lean"],
                        "source": v["source"],
                        "laws": sorted(v["laws"]),
                    }
                    for _, v in sorted(checklist_opaque.items())
                ],
                "verified_drops": [checklist_drops[k] for k in sorted(checklist_drops)],
                "lazy_globals": sorted(checklist_lazy),
                "package_assumptions": checklist_pkg_assumptions,
            },
            "laws": laws_out,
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
        "packages": packages_out,
    }


def render_markdown(report):
    """Render the audit report dictionary as Markdown."""
    out = []
    meta = report["metadata"]
    pkg_names = ", ".join(p["package"] for p in report["packages"])
    out.append(f"# Lawful Audit Report: {pkg_names}")
    out.append("")
    out.append("## Shared Trusted Computing Base")
    out.append("")
    out.append(f"- **Proved (current proofs):** {'yes' if meta['proved'] else 'no (extracted only)'}")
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
            crates = ", ".join(f"`{c}`" for c in m.get("crates", [])) or "(none)"
            out.append(f"  - {m['source']}: {crates}")
    out.append("")

    for pkg in report["packages"]:
        out.append(f"## Crate `{pkg['package']}`")
        out.append("")
        if not pkg["laws"]:
            out.append("_No laws or lawful trait implementations found._")
            out.append("")
            continue

        out.append("| Law | Link to production | Lawful % | Model crates | `-abstract-externals` | Opaque types |")
        out.append("| --- | --- | ---: | --- | ---: | ---: |")
        for law in pkg["laws"]:
            label = f"`{law['name']}`" + (" _(trait law)_" if law["kind"] == "trait_law" else "")
            lnk = law["link_to_production"] or "—"
            c = law["counts"]
            pct = f"{c['lawful_percent']:.1f}% ({c['lawful_lines']}/{c['lawful_lines'] + c['production_lines']})"
            mcs = ", ".join(f"`{m['crate']}`" for m in law["model_crates"]) or "—"
            out.append(
                f"| {label} | {lnk} | {pct} | {mcs} | {len(law['abstract_externals'])} | {len(law['opaque_types'])} |"
            )
        out.append("")

        s = pkg["summary"]
        out.append("### Audit Checklist")
        out.append("")

        if s["lawful_files_by_role"]:
            out.append("**Trusted `lawful/` files:**")
            for r, files_list in s["lawful_files_by_role"].items():
                out.append(f"- **{r}**: " + ", ".join(f"`{f}`" for f in files_list))
            out.append("")

        if s["model_crates"]:
            out.append("**Third-party crate models (`[[models]]`):**")
            for m in s["model_crates"]:
                src = f" ({m['source']})" if m.get("source") else ""
                out.append(f"- `{m['crate']}`{src}: " + ", ".join(f"`{f}`" for f in m["files"]))
            out.append("")

        if s["abstract_externals"]:
            out.append("**`-abstract-externals` used by laws:**")
            for ext in s["abstract_externals"]:
                comment = f" — {ext['comment']}" if ext.get("comment") else ""
                laws_list = ", ".join(f"`{l}`" for l in ext["laws"])
                out.append(f"- `{ext['key']}` (laws: {laws_list}){comment}")
            out.append("")

        if s["opaque_types"]:
            out.append("**Reachable opaque types (pure-drop assumption):**")
            for ot in s["opaque_types"]:
                name = ot["rust"] or ot["lean"]
                laws_list = ", ".join(f"`{l}`" for l in ot["laws"])
                out.append(f"- `{name}` [{ot['source']}] (laws: {laws_list})")
            out.append("")

        if s["verified_drops"]:
            out.append("**Verified pure drops (`drops.py` -> `-assume-pure-drop`):**")
            for d in s["verified_drops"]:
                out.append(f"- `{d['type']}` ({d['entry']})")
            out.append("")

        if s["lazy_globals"]:
            out.append("**`LazyLock` / `OnceLock` statics (assumed deterministic and effect-free):**")
            for g in s["lazy_globals"]:
                out.append(f"- `{g}`")
            out.append("")

        if s["package_assumptions"]:
            out.append("**Package/part-level tooling assumptions (`lawful.toml`):**")
            for a in s["package_assumptions"]:
                out.append(f"- `{a['option']}` ({a['entry']}): {a['assumption']}")
            out.append("")

        out.append("### Per-Law Trusted Dependencies")
        out.append("")
        for law in pkg["laws"]:
            loc = (
                f" (`{law['file']}:{law['lines'][0]}-{law['lines'][1]}`)"
                if law.get("file") and law.get("lines") else ""
            )
            out.append(f"#### `{law['name']}`{loc}")
            out.append("")
            if law["link_to_production"]:
                out.append(f"- **Link to production:** {law['link_to_production']}")
            c = law["counts"]
            out.append(
                f"- **Lines:** {c['lawful_lines']} lawful ({c['lawful_percent']:.1f}%), "
                f"{c['production_lines']} production, {c['model_crate_lines']} model-crate"
            )

            if law["assumed_traits"]:
                out.append("- **Assumed traits:**")
                for at in law["assumed_traits"]:
                    at_loc = f" (`{at['file']}:{at['lo']}-{at['hi']}`)" if at.get("file") else ""
                    out.append(f"  - `{at['trait']}::{at['trait_law']}`{at_loc}")

            if law["lawful_code"]:
                out.append("- **Trusted `lawful/` code:**")
                for r, files_list in law["lawful_code"].items():
                    for fentry in files_list:
                        fns = ", ".join(
                            f"`{fn['rust'].split('::')[-1]}` ({fn['lo']}-{fn['hi']})" for fn in fentry["functions"]
                        )
                        out.append(f"  - [{r}] `{fentry['file']}`: {fns}")

            if law["model_crates"]:
                out.append("- **Third-party crate models:**")
                for mc in law["model_crates"]:
                    for fentry in mc["files"]:
                        fns = ", ".join(
                            f"`{fn['rust'].split('::')[-1]}` ({fn['lo']}-{fn['hi']})" for fn in fentry["functions"]
                        )
                        out.append(f"  - `{mc['crate']}` / `{fentry['file']}`: {fns}")

            if law["abstract_externals"]:
                out.append("- **`-abstract-externals` used:**")
                for ext in law["abstract_externals"]:
                    label = f"`{ext['pattern']}`" if ext.get("pattern") else f"`{ext['field']}`"
                    extra = f" (field `{ext['field']}`)" if ext.get("pattern") else ""
                    out.append(f"  - {label}{extra}")

            if law["opaque_types"]:
                out.append("- **Reachable opaque types:**")
                for ot in law["opaque_types"]:
                    out.append(f"  - `{ot['rust'] or ot['lean']}` [{ot['source']}]")

            if law["package_assumptions"]:
                out.append(
                    "- **Package/part-level assumptions:** "
                    + ", ".join(f"`{a['option']}`" for a in law["package_assumptions"])
                )
            out.append("")

    return "\n".join(out).rstrip() + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", required=True, help="JSON manifest written by cargo lawful audit")
    parser.add_argument("--format", choices=["md", "json"], default="md")
    parser.add_argument("-o", "--output", help="write report here instead of stdout")
    args = parser.parse_args()

    manifest = json.loads(Path(args.input).read_text())
    report = analyze(manifest)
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
