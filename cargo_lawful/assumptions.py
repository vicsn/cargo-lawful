"""The options of lawful.toml that assume something, and whose code each assumption is about."""

import re

from .patterns import pattern_elements, STD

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
# Whose code an assumption is about, from the one that weighs most: the workspace's own crates,
# which the laws are about, the crates it depends on, and the standard library. An assumption
# that the package already makes through another option weighs nothing more.
TIERS = ("target", "dependency", "std")
TIER_NAMES = {"target": "target code", "dependency": "a dependency", "std": "the standard library",
              "held": "already assumed"}
WEIGHT = {"target": 0, "dependency": 1, "std": 2, "held": 3}


def segments(path):
    """A Rust path without its generic arguments, as a tuple of segments."""
    depth, out = 0, ""
    for c in path:
        depth += {"<": 1, ">": -1}.get(c, 0)
        if depth == 0 and c != ">":
            out += c
    return tuple(out.strip().split("::"))


def crate_of(pattern):
    """The crate of the item that a pattern or a Rust path names: of the trait, for an
    implementation block that stands first."""
    found = re.match(r"\{impl(?:<[^>]*>)? ([A-Za-z_]\w*)|([A-Za-z_]\w*)", pattern.strip())
    return (found[1] or found[2]) if found else ""


def tier_of(pattern, workspace):
    """The tier of what a pattern or a Rust path names: workspace holds the crates of the
    workspace, by the names that Rust paths give them."""
    crate = crate_of(pattern)
    return "std" if crate in STD else "target" if crate in workspace or crate == "crate" else "dependency"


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


def implemented(element):
    """The trait of an element that is an implementation block, {impl Trait for Type}, without
    its arguments, or none."""
    found = re.match(r"\{impl(?:<[^{}]*?>)? ([\w:]+)(?:<.*>)? for ", element)
    return found[1] if found else None


def covers(pattern, path):
    """Whether a name pattern covers the item at a Rust path, as Aeneas writes it: _ covers any
    element, {impl Trait for _} the implementations of the trait, * the rest, and a pattern
    covers what its item contains. A pattern that starts with an implementation names it
    wherever its module is. Generic arguments are not compared."""
    elements, parts = pattern_elements(path), pattern_elements(pattern)
    if parts[0].startswith("{"):
        blocks = [i for i, element in enumerate(elements) if element.startswith("{")]
        elements = elements[blocks[0]:] if blocks else []
    for i, part in enumerate(parts):
        if part == "*":
            return True
        if i >= len(elements):
            return False
        if part == "_":
            continue
        if part.startswith("{"):
            if not elements[i].startswith("{") or implemented(part) not in (None, implemented(elements[i])):
                return False
        elif part.split("<")[0] != elements[i].split("<")[0]:
            return False
    return True


def match_external_pattern(field, rust_doc, patterns):
    """Match an Aeneas Externals field name (or its doc Rust path) to a -abstract-externals pattern."""
    if rust_doc:
        stripped = "::".join(segments(rust_doc))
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


def classify_options(entry, workspace=()):
    """Classify package/part Charon and Aeneas options into assuming vs non-assuming. Returns
    the assumptions, each with its tier, the explicit --opaque patterns and the
    -abstract-externals patterns."""
    assumptions = []
    explicit_opaque = []
    abstract_externals = []

    if entry.get("silence_tracing"):
        assumptions.append({
            "kind": "silence-tracing",
            "option": "silence-tracing = true",
            "tier": "dependency",
            "assumption": "logging, and computing what is logged, changes nothing that a law observes",
        })

    for opt in entry.get("charon", []):
        if opt.startswith("--opaque="):
            explicit_opaque.append(opt.split("=", 1)[1])
        elif opt.startswith("--inline="):
            pat = opt.split("=", 1)[1]
            note = ("implementations that override a provided trait method do the same; "
                    "for stdlib items, specializations match the generic body")
            assumptions.append({"kind": "charon-inline", "option": opt, "pattern": pat,
                                "tier": tier_of(pat, workspace), "assumption": note})
        elif opt.startswith("--inline-mut=") or opt == "--inline-mut-closures":
            pat = opt.split("=", 1)[1] if "=" in opt else ""
            if not pat or pat.startswith(STD_PREFIXES):
                assumptions.append({
                    "kind": "charon-inline-mut",
                    "option": opt,
                    "pattern": pat,
                    "tier": "std",
                    "assumption": "for stdlib items, specializations match the generic body",
                })
        elif opt.startswith("--include="):
            pat = opt.split("=", 1)[1]
            if pat.startswith(STD_PREFIXES):
                assumptions.append({
                    "kind": "charon-std-include",
                    "option": opt,
                    "pattern": pat,
                    "tier": "std",
                    "assumption": "specializations of this standard-library item match its generic body",
                })
        elif not any(opt.startswith(p) for p in SOUND_CHARON_PREFIXES):
            assumptions.append({
                "kind": "charon-other",
                "option": opt,
                "tier": "target",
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
                "tier": "target",
                "assumption": "unclassified Aeneas option (audit manually)",
            })
            i += 1

    return assumptions, explicit_opaque, abstract_externals
