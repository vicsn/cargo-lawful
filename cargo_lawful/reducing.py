"""cargo lawful reduce: which options of lawful.toml that assume something can go, and what
going without each would cost. It tries, proves nothing and changes nothing."""

import collections
import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import time

from .assumptions import (classify_options, covers, match_external_pattern, segments, tier_of,
                          TIER_NAMES, TIERS, WEIGHT)
from .auditing import entry_traces, workspace_crates
from .config import BUNDLE, package_cfg, packages, REDUCE, SILENCE
from .derive import derive_and_extract, derived_key
from .lean import extraction_project
from .models import model_inputs
from .patterns import simple_pattern
from .store import files, fingerprint, load, save, source_inputs
from .term import session, status

# The verdicts, from what costs nothing to what stays:
#   dead       no law reaches what the option names: delete it
#   redundant  the extraction is the same without it: delete it
#   positive   the extraction does without it, and what that leaves opaque is code of a lower
#              tier, or already assumed
#   neutral    it leaves code of the same tier opaque
#   negative   it leaves code of a higher tier opaque
#   needed     a law runs what the option gives, or no trial knows how to do without it
#   blocked    the package does not extract without it
VERDICTS = ("dead", "redundant", "positive", "neutral", "negative", "needed", "blocked")
FREE = ("dead", "redundant", "positive")
ABSTRACT = "it returns on every input, and its result depends only on its arguments"
PURE_DROP = "dropping a value of it has no effect and does not panic"


class Reach:
    """What the laws and the trait laws of an entry reach in its extraction, from the rows that
    the audit traces: the Rust path of each definition, the abstracted externals and the opaque
    types, each with the laws that reach it."""

    def __init__(self, traces, abstracted):
        self.paths = collections.defaultdict(set)
        self.externals = collections.defaultdict(set)
        self.opaque_types = collections.defaultdict(set)
        for trace in traces:
            for line in Path(trace["path"]).read_text().splitlines():
                fields = line.split("\t")
                if fields[0] in ("fn", "type") and len(fields) == 8:
                    self.paths[fields[3]].add(fields[1])
                elif fields[0] == "external" and len(fields) == 5:
                    pattern = match_external_pattern(fields[3], fields[4], abstracted)
                    self.externals[pattern or fields[3]].add(fields[1])
                elif fields[0] == "opaque_type" and len(fields) == 7:
                    self.opaque_types[fields[3] or fields[2]].add(fields[1])

    def running(self, pattern):
        """The laws that reach a definition that the pattern names."""
        return sorted({law for path, laws in self.paths.items() if covers(pattern, path)
                       for law in laws})

    def reaching(self, paths):
        """The laws that reach one of the definitions, by their Rust paths."""
        return sorted({law for path in paths for law in self.paths.get(path, ())})


def candidates(pcfg, derived, why, reach, workspace):
    """The options of an entry that assume something, as the audit classifies them: the
    abstracted externals, the options of Charon and of lawful.toml, and the opaque types that a
    law reaches, by the option that leaves each opaque."""
    options = dict(charon=pcfg["charon"], aeneas=pcfg["aeneas"], silence_tracing=pcfg["silence"])
    assumptions, opaque, abstracted = classify_options(options, workspace)
    found = [dict(kind="abstract", option=f"-abstract-externals {pattern}", pattern=pattern,
                  tier=tier_of(pattern, workspace), assumption=ABSTRACT) for pattern in abstracted]
    found += assumptions
    given = [(pattern, False) for pattern in opaque]
    given += [(option.split("=", 1)[1], True) for option in derived if option.startswith("--opaque=")]
    for path, laws in sorted(reach.opaque_types.items()):
        name = "::".join(segments(path))
        owner = next(((pattern, was_derived) for pattern, was_derived in given
                      if covers(pattern, path)), None)
        if owner and not any(c["option"] == f"--opaque={owner[0]}" for c in found):
            found.append(dict(kind="opaque-type", option=f"--opaque={owner[0]}", pattern=owner[0],
                              tier=tier_of(name, workspace), assumption=PURE_DROP,
                              laws=sorted(laws), derived=why.get(f"--opaque={owner[0]}", "an extraction "
                                                                 "that failed") if owner[1] else None))
    return found, abstracted


def static(candidate, reach):
    """The verdict that the traces alone give, with its reason, or none: the option needs a trial."""
    kind, pattern = candidate["kind"], candidate.get("pattern")
    if kind == "abstract":
        laws = sorted(reach.externals.get(pattern, ()))
        return None if laws else ("dead", "no law reaches the function", [])
    if kind == "charon-std-include":
        laws = reach.running(pattern)
        # One that no law reaches may still be what lets the package extract: a trial tells.
        return ("needed", "laws run its body: without it the function is opaque", laws) if laws else None
    if kind in ("charon-other", "aeneas-other"):
        return "needed", "an unclassified option: no trial knows how to do without it", []
    if kind == "opaque-type" and candidate["derived"]:
        return "blocked", f"cargo lawful derived it: {candidate['derived']}", candidate["laws"]
    return None


def without(pcfg, candidate, includes=()):
    """The options of an entry without the candidate: an abstracted function is included
    instead, so that it has a body, and so is each of includes."""
    charon, aeneas, silent = list(pcfg["charon"]), list(pcfg["aeneas"]), pcfg["silence"]
    if candidate["kind"] == "abstract":
        at = next(i for i in range(len(aeneas) - 1)
                  if aeneas[i] == "-abstract-externals" and aeneas[i + 1] == candidate["pattern"])
        del aeneas[at:at + 2]
        charon.append("--include=" + simple_pattern(candidate["pattern"]))
    elif candidate["kind"] == "silence-tracing":
        silent = False
    else:
        charon.remove(candidate["option"])
    charon += [f"--include={pattern}" for pattern in includes if f"--include={pattern}" not in charon]
    return charon, aeneas, silent


def flattened(cfg, name, charon, aeneas, silent):
    """The configuration in which the package or part name has these options and no other."""
    package, _, part = name.partition(".")
    table = dict(cfg["package"].get(package, {}))
    own = {"charon": charon, "aeneas": aeneas, SILENCE: silent}
    if part:
        table["part"] = {**table["part"], part: {**table["part"][part], **own}}
    else:
        table.update(own)
    return dict(cfg, charon=[], aeneas=[], package={**cfg["package"], package: table})


def trial(root, out, cfg, package, entry, options, seed, timeout):
    """Extract the entry with other options, beside its extraction and not over it, repairing
    failures as extract does. Returns why it failed, or none, and the options that the repairs
    added to seed, those of the extraction."""
    name = entry["package"] + REDUCE
    other = flattened(cfg, entry["package"], *options)
    path = out / "derived.json"
    kept = path.read_bytes() if path.exists() else None
    save(path, dict(key=derived_key(root, other), charon={name: list(seed)}))
    said = io.StringIO()
    session.deadline = time.monotonic() + timeout
    try:
        with contextlib.redirect_stderr(said):
            derive_and_extract(root, out, other, package, dict(entry, package=name, lib=entry["lib"] + "Reduce"))
        error = None
    except Exception as failure:  # a trial that breaks is a verdict, not the end of the others
        stuck = [line.split("Unrepaired", 1)[1].strip() for line in said.getvalue().splitlines()
                 if "Unrepaired" in line]
        error = (f"the extraction ran for more than {timeout} s" if time.monotonic() >= session.deadline
                 else "; ".join(stuck[:2]) or str(failure))
    finally:
        session.deadline = None
        added = [o for o in (load(path) or {}).get("charon", {}).get(name, []) if o not in seed]
        if kept is None:
            path.unlink(missing_ok=True)
        else:
            path.write_bytes(kept)
    return error, added


def blocks(path):
    """The definitions of a file that Aeneas wrote, by the first line of their doc comments, which
    holds the Rust path."""
    if not path.exists():
        return {}
    pieces = re.split(r"(?m)^(?=/-- \[)", path.read_text())
    return {piece.split("\n", 1)[0]: piece for piece in pieces if piece.startswith("/-- [")}


def rust_path(head):
    """The Rust path in the first line of a doc comment of Aeneas."""
    found = re.match(r"/-- \[(.*)\]", head)
    return found[1] if found else head


def compare(out, entry, removed, opaque, repairs, workspace):
    """What the trial changed of the extraction: whether nothing, the definitions that changed
    or are new, how many gained a body, and what is opaque only now, each with its tier: the
    constants without a definition, the definitions that lost theirs, and what the repairs of
    the trial left out. One that an --opaque of the entry already names is held."""
    base, tried = out / "gen" / entry["package"], out / "gen" / (entry["package"] + REDUCE)
    lib = entry["lib"]

    def text(directory, name):
        return (directory / f"{name}.lean").read_text().replace(lib + "Reduce", lib)

    same = all(text(base, name) == text(tried, name) for name in ("Types", "Funs"))
    before, after = blocks(base / "Funs.lean"), blocks(tried / "Funs.lean")
    changed = sorted({rust_path(head) for head, piece in after.items()
                      if before.get(head, "").replace(lib + "Reduce", lib) != piece.replace(lib + "Reduce", lib)})
    gained = len(set(after) - set(before))
    introduced = [(rust_path(head), tier_of(rust_path(head), workspace)) for head in set(before) - set(after)]
    introduced += [(option.split("=", 1)[1], tier_of(option.split("=", 1)[1], workspace)) for option in repairs
                   if option.startswith(("--opaque=", "--hide-traits="))]
    for name in ("FunsExternal", "TypesExternal"):
        known = {rust_path(head) for head in blocks(base / f"{name}.lean")}
        for head in blocks(tried / f"{name}.lean"):
            path = rust_path(head)
            if path in known or path in removed:
                continue
            tier = "held" if any(covers(pattern, path) for pattern in opaque) else tier_of(path, workspace)
            introduced.append((path, tier))
    return same, changed, gained, sorted(set(introduced))


def judge(tier, introduced):
    """The verdict on an extraction that does without an assumption of tier, by the tiers of
    what it leaves opaque."""
    weights = [WEIGHT[t] for _, t in introduced]
    if any(w < WEIGHT[tier] for w in weights):
        return "negative"
    return "neutral" if any(w == WEIGHT[tier] for w in weights) else "positive"


def attempt_without(root, out, cfg, package, entry, pcfg, candidate, seed, reach, workspace, args):
    """Try the entry without one option. An extraction that leaves opaque code of the option's
    tier or above is tried again with that code included, --depth times in all."""
    opaque = [o.split("=", 1)[1] for o in pcfg["charon"] + seed if o.startswith("--opaque=")]
    removed = {candidate.get("pattern")}
    includes, result = [], None
    for depth in range(args.depth):
        options = without(pcfg, candidate, includes)
        error, added = trial(root, out, cfg, package, entry, options, seed, args.timeout)
        if error:
            if result is None:
                return dict(verdict="blocked", reason=error, timed_out="ran for more than" in error)
            result["reason"] += f"; with those included too, {error}"
            return result
        same, changed, gained, introduced = compare(out, entry, removed, opaque, added, workspace)
        if same and candidate["kind"] != "abstract":
            return dict(verdict="redundant", reason="the extraction is the same without it")
        verdict = judge(candidate["tier"], introduced)
        laws = sorted(set(reach.reaching(changed)) | set(reach.externals.get(candidate.get("pattern"), ())))
        result = dict(
            verdict=verdict, introduced=introduced, gained=gained, laws=laws, needed=added,
            replace=[o for o in options[0] if o not in pcfg["charon"]],
            reason="it extracts without it" + (f", {depth} deeper" if depth else ""))
        deeper = [simple_pattern("::".join(segments(path))) for path, tier in introduced
                  if tier != "held" and WEIGHT[tier] <= WEIGHT[candidate["tier"]]]
        if verdict == "positive" or not deeper:
            break
        includes += [pattern for pattern in deeper if pattern not in includes]
    return result


def cached(out, key, compute):
    """The result of a trial, which is kept by what it depends on."""
    path = out / "reduce" / "trials.json"
    kept = load(path) or {}
    if key in kept:
        return dict(kept[key], cached=True)
    started = time.monotonic()
    result = dict(compute(), seconds=round(time.monotonic() - started, 1))
    # A trial that ran out of time may end with more of it.
    if not result.get("timed_out"):
        kept = load(path) or {}
        kept[key] = result
        save(path, kept)
    return result


def reduce_entry(root, out, cfg, package, entry, traces, workspace, inputs, args):
    """The verdict on each option of one entry that assumes something."""
    pcfg = package_cfg(cfg, entry["package"])
    saved = load(out / "derived.json") or {}
    seed = saved.get("charon", {}).get(entry["package"], [])
    why = saved.get("why", {}).get(entry["package"], {})
    abstracted = [pcfg["aeneas"][i + 1] for i, a in enumerate(pcfg["aeneas"][:-1])
                  if a == "-abstract-externals"]
    reach = Reach(traces, abstracted)
    found, _ = candidates(pcfg, seed, why, reach, workspace)
    rows = []
    for candidate in found:
        if args.option and not any(pattern in candidate["option"] for pattern in args.option):
            continue
        row = dict(entry=entry["package"], option=candidate["option"], kind=candidate["kind"],
                   tier=candidate["tier"], assumption=candidate["assumption"])
        verdict = static(candidate, reach)
        if verdict:
            row.update(verdict=verdict[0], reason=verdict[1], laws=verdict[2], static=True)
        elif args.static:
            row.update(verdict="untried", reason="it needs a trial extraction", static=True,
                       laws=sorted(reach.externals.get(candidate.get("pattern"), ())))
        else:
            status("Trying", f"{entry['package']} without {candidate['option']}")
            key = hashlib.sha256(json.dumps(
                [inputs, entry["package"], candidate["option"], args.depth]).encode()).hexdigest()
            row.update(cached(out, key, lambda: attempt_without(
                root, out, cfg, package, entry, pcfg, candidate, seed, reach, workspace, args)))
            color = {"positive": "1;32", "redundant": "1;32"}.get(row["verdict"], "1;33")
            status(row["verdict"].capitalize(), row["reason"]
                   + (" (kept from an earlier run)" if row.get("cached") else f" ({row['seconds']} s)"), color)
        rows.append(row)
    return rows


def tally(rows):
    """The assumptions by tier, now and once every dead, redundant and positive option is taken:
    those go, and what the positive ones leave opaque comes, once each."""
    now = collections.Counter(row["tier"] for row in rows)
    then = collections.Counter(row["tier"] for row in rows if row["verdict"] not in FREE)
    came = {(row["entry"], path): tier for row in rows if row["verdict"] == "positive"
            for path, tier in row.get("introduced", []) if tier != "held"}
    then.update(came.values())
    return {tier: [now[tier], then[tier]] for tier in TIERS}


def show(rows):
    """The report: the options of each entry by verdict, and the tally."""
    order = {verdict: i for i, verdict in enumerate((*VERDICTS, "untried"))}
    for entry in dict.fromkeys(row["entry"] for row in rows):
        print(f"## {entry}\n")
        for row in sorted((r for r in rows if r["entry"] == entry),
                          key=lambda r: (order[r["verdict"]], r["option"])):
            print(f"{row['verdict']:>10}  {row['option']}")
            print(f"{'':>12}assumes of {TIER_NAMES[row['tier']]}: {row['assumption']}")
            print(f"{'':>12}{row['reason']}")
            if row.get("introduced"):
                print(f"{'':>12}leaves opaque: " + ", ".join(
                    f"{path} ({TIER_NAMES[tier]})" for path, tier in row["introduced"]))
            if row.get("replace"):
                print(f"{'':>12}write instead: " + " ".join(row["replace"])
                      + (f"; {row['gained']} definitions gain a body" if row.get("gained") else ""))
            if row.get("needed"):
                print(f"{'':>12}the extraction then needs: " + " ".join(row["needed"]))
            if row.get("laws") and row["verdict"] not in ("dead", "redundant"):
                print(f"{'':>12}laws: " + ", ".join(row["laws"]))
        print()
    counts = collections.Counter(row["verdict"] for row in rows)
    print(f"{len(rows)} option{'s'[:len(rows) != 1]} that assume{'s'[:len(rows) == 1]} something: "
          + ", ".join(f"{counts[v]} {v}" for v in (*VERDICTS, "untried") if counts[v]))
    print("Assumptions by whose code they are about, now and with every dead, redundant and "
          "positive option taken:")
    for tier, (now, then) in tally(rows).items():
        print(f"  {TIER_NAMES[tier]:<22}{now:>4} -> {then}")


def reduce(root, out, cfg, metadata, artifacts, result, args):
    """Report, for the selected packages, which options that assume something the extraction
    does without. The extraction of each must be current: a trial is compared with it."""
    entries = [e for e in result["packages"] if e["laws"] or e["impls"]]
    if not entries:
        raise ValueError("reduce needs an Aeneas extraction with laws or lawful implementations")
    dest = out / "audit"
    dest.mkdir(exist_ok=True)
    lean = extraction_project(root, out, cfg, entries)
    models = {crate.replace("-", "_") for source in cfg["models"] for crate in source["crates"]}
    traced = {entry["package"]: entry_traces(lean, dest, entry, models, None)[0] for entry in entries}
    workspace = set(workspace_crates(metadata))
    by_name = {p["name"]: p for p in packages(root, metadata, None)}
    inputs = [source_inputs(root, out, artifacts), fingerprint(BUNDLE, files(BUNDLE)),
              model_inputs(root, cfg)]
    rows = []
    for entry in entries:
        rows += reduce_entry(root, out, cfg, by_name[entry["cargo"]], entry, traced[entry["package"]], workspace,
                             inputs, args)
    if args.json:
        print(json.dumps(dict(options=rows, tiers=tally(rows)), indent=2))
    else:
        show(rows)
