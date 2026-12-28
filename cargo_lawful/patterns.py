"""The name patterns of Charon, and what to try on a known failure."""

import json
import re

from .term import ANSI, session, status

def span_of(meta):
    """The file and the first and last positions of an item of a translation, or None."""
    span = meta.get("span") or {}
    data = (span.get("Untagged") or span.get("Tagged") or span).get("data")
    if not data:
        return None
    return data["file_id"], (data["beg"]["line"], data["beg"]["col"]), \
        (data["end"]["line"], data["end"]["col"])


def name_pattern(name):
    """A Charon pattern of an item: its path, with _ for each implementation block."""
    return "::".join(e["Ident"][0] if "Ident" in e else "_" for e in name)


def simple_pattern(pattern):
    """A name pattern of Aeneas with _ for each implementation block, which Charon parses."""
    out, depth = "", 0
    for c in pattern:
        if c == "{":
            if depth == 0:
                out += "_"
            depth += 1
        elif c == "}":
            depth -= 1
        elif depth == 0:
            out += c
    return out


STD = {"core", "alloc", "std"}


def trait_path(decl):
    """The path of a trait, without the arguments that Charon specializes a copy of it to."""
    return "::".join(e["Ident"][0] for e in decl["item_meta"]["name"] if "Ident" in e)


# Hints for the failures that no derived option repairs: what has worked on them.
HINTS = [
    (r"Breaks to outer loops are not supported",
     "Aeneas can not structure this loop: try --mir=elaborated in charon of the package's table"),
    (r"failed to synthesize(?:.*\n){0,3}?.*Discriminant",
     "Lean has no Discriminant instance for an enum that the code compares through a helper of the "
     "standard library (Result::is_err, a derived Ord): leave the helper opaque with --opaque=<item> "
     "if no proof reads it, or call a modeled one (is_ok) in lawful code"),
    (r"Found unexpected constant: \(\)",
     "Aeneas does not translate an inlined Iterator method that breaks with ControlFlow<(), ()> "
     "(any, all, find): remove its --inline, and state the law on the path before the call"),
    (r"can't find crate for",
     "the cache of Charon is stale: delete <output>/cache/charon and extract again"),
    (r"Can not instantiate a type parameter with `([\w:]+)[^`]*`: the trait object type",
     "lawful.toml accepts no -ignore-drop-code. {0} holds a trait object, whose drop Aeneas can not "
     "see: if no proof reads a value of the type, leave it opaque with --opaque={0} in charon of the "
     "package's table, and write beside it what that assumes (dropping it returns and has no effect)"),
    (r"Can not instantiate a type parameter with `([\w:]+)[^`]*`: the type `[^`]*` is opaque and "
     r"its drop code is unknown",
     "lawful.toml accepts no -ignore-drop-code. Extract {0} with --include={0} in charon of the "
     "package's table, so that cargo lawful can verify that its drop has no effect, or state the "
     "law on the path before a value of that type is passed to generic code"),
    (r"failed to synthesize\s+Decidable \w+",
     "Aeneas wrote a comparison as a proposition where the code binds a bool: the value of an if or "
     "a match with a branch that ends in a comparison (let b = if c { true } else { x <= y }). In "
     "lawful code write that branch as if x <= y { true } else { false }; a production function "
     "that does it stays out of reach until Aeneas is fixed: state the law on what it calls"),
    (r"(?i)\bcoroutine\b|async (?:fn|block|closure)s? (?:is|are) not supported",
     "Charon and Aeneas translate no async code: state the law on a synchronous function that it "
     "calls, or on a model that another law or a test links to production"),
]




def hints(output):
    """What to try on a failure, when its output is one we know."""
    output = ANSI.sub("", output)
    for pattern, advice in HINTS:
        for match in re.finditer(pattern, output):
            # An advice with {0} is about what the message names.
            said = advice.format(*match.groups()) if match.groups() else advice
            if said not in session.hinted:
                session.hinted.add(said)
                status("Hint", said, "1;36")


def shared_options(cfg, name):
    """The options of Charon that two or more tables [package.<other>] of lawful.toml give, for a
    package without a table: what the workspace needs is likely needed here too."""
    if name in cfg["package"]:
        return []
    counts = {}
    for other, table in cfg["package"].items():
        for option in dict.fromkeys(table.get("charon", [])):
            counts[option] = counts.get(option, 0) + 1
    return [option for option, count in counts.items() if count > 1]


# The option of Charon whose pattern must name an item of the translation to do anything. An
# --opaque that names nothing leaves nothing out, which is what it asks for, and the functions that
# --inline names are gone from the translation once they are inlined.
MATCHED = ("--include",)


def pattern_elements(pattern):
    """The elements of a name pattern: its parts between ::, outside brackets."""
    out, depth, current, i = [], 0, "", 0
    while i < len(pattern):
        c = pattern[i]
        if depth == 0 and pattern.startswith("::", i):
            out.append(current)
            current, i = "", i + 2
            continue
        depth += (c in "{<([") - (c in "}>)]" and not pattern.endswith("->", 0, i + 1))
        current += c
        i += 1
    return out + [current]


def pattern_matches(pattern, name):
    """Whether a name pattern of Charon covers the item named name (as the translation names it):
    _ matches any element, {impl ...} an implementation, * the rest, and a pattern covers what
    its item contains."""
    for i, element in enumerate(pattern_elements(pattern)):
        if element == "*":
            return True
        if i >= len(name):
            return False
        ident = name[i]["Ident"][0] if "Ident" in name[i] else None
        if element == "_":
            continue
        if element.startswith("{"):
            if ident is not None:
                return False
        elif ident != element.split("<")[0]:
            return False
    return True


def item_names(crate):
    """The names of the items of a translation, and of the methods of its traits."""
    names = [d["item_meta"]["name"] for key in ("fun_decls", "type_decls", "trait_decls",
                                                "trait_impls", "global_decls")
             for d in crate.get(key, []) if d]
    names += [m["skip_binder"]["item_meta"]["name"] for t in crate.get("trait_decls", []) if t
              for m in t.get("methods", []) if m and "item_meta" in m.get("skip_binder", {})]
    return names


def unmatched_patterns(options, crate):
    """The options --include whose pattern covers no item
    of the translation, each with the items of the same last name: an option that names nothing
    changes nothing, and Charon does not say so."""
    names = item_names(crate)
    found = []
    for option in options:
        verb, given, pattern = option.partition("=")
        if verb not in MATCHED or not given or any(pattern_matches(pattern, n) for n in names):
            continue
        last = pattern_elements(pattern)[-1].split("<")[0]
        near = sorted({name_pattern(n) for n in names if n and n[-1].get("Ident", [None])[0] == last})
        found.append((option, near[:4]))
    return found


def warn_unmatched(cfg, llbc):
    """Warn once of each --include of the configuration that names no item of the translation."""
    options = [o for o in cfg["charon"] if o.startswith(MATCHED) and o not in session.warned]
    # A probe starts elsewhere than the laws that the options were written for.
    if not options or not llbc.exists() or cfg.get("probe"):
        return
    for option, near in unmatched_patterns(options, json.loads(llbc.read_bytes())["translated"]):
        session.warned.add(option)
        status("Unmatched", f"{option} names no item of the translation"
               + (f"; did you mean {', '.join(near)}?" if near else
                  ": nothing that the extraction reaches has this path"), "1;33")
