#!/usr/bin/env python3
"""Report how much of the code each lawful law runs is lawful code and how much is production.

Inputs:
  --laws    TARGET=TSV pairs: the #law_coverage output of the laws module TARGET, which lists
              every extracted function each law reaches, the law itself included

A law runs the source lines of every function it reaches. A line is lawful if it lies in a
lawful module (lawful.rs or lawful/), which an auditor reads rather than Lean proves about, and
production otherwise. A law about a model runs lawful code alone; public.py says how the model is
linked to production. Lawful lines are split by the role of their file:
  statement   laws.rs and the rest of laws/ (inputs, terms): what the law says
  attacker    laws/attacker.rs: what the adversary controls
  model       environment/model and the shared hash model: what production does not compute
  harness     environment/harness: plumbing that runs production
  extract     environment/extract: searches whose result the law checks
  other       any other file of a lawful module
The doc line groups them as statement, assumptions (attacker and model) and plumbing (harness,
extract and other), each a share of all the lines the law runs. Lines outside the repository (Rust's core library, which Aeneas extracts
from /rustc) count as neither. Lines are counted once per law, so a loop that Aeneas extracts
as a function of its own does not count twice.

Without a flag the script prints one row per law. With --write it sets the last line of each
law's doc comment to the percentage of lawful lines; with --check it fails if any such line
is missing or differs.
"""

import argparse
import collections
import os
import re
import sys

ROOT = os.getcwd()
# "trusted" is the wording of the versions before 0.19.0, which --write replaces.
MARKER = re.compile(r"^(\s*)/// Depends \d+% on (trusted|formal|lawful) code")
ROLES = ("statement", "attacker", "model", "harness", "extract", "other")
GROUPS = {
    "statement": ("statement",),
    "assumptions": ("attacker", "model"),
    "plumbing": ("harness", "extract", "other"),
}


def is_lawful(path):
    """Whether a path of the repository is in a lawful module."""
    return path.endswith("/lawful.rs") or "/lawful/" in path


def role(path):
    """The role of a file of a lawful module, from its path below lawful/."""
    rest = path.split("/lawful/", 1)[1] if "/lawful/" in path else ""
    # The attacker lives in laws/ but is an assumption, not the statement.
    if rest == "laws/attacker.rs" or rest.startswith("laws/attacker/"):
        return "attacker"
    if rest == "laws.rs" or rest.startswith("laws/"):
        return "statement"
    if rest == "environment.rs" or rest.startswith("environment/model"):
        return "model"
    if rest.startswith("environment/harness"):
        return "harness"
    if rest.startswith("environment/extract"):
        return "extract"
    return "other"


def repo_path(target, file):
    """The path of `file` from the repository root, or None if it lies outside it."""
    if os.path.isabs(file):
        return None
    # cargo lawful runs Charon at the repository root, so the extraction records paths from it.
    path = os.path.normpath(file)
    return None if path.startswith("..") else path


def lines_by_law(pairs):
    """For each (law file, law), the lines it runs, by file."""
    spans = collections.defaultdict(lambda: collections.defaultdict(set))
    for pair in pairs:
        target, tsv = pair.split("=", 1)
        key = None
        for row in open(tsv):
            fields = row.rstrip("\n").split("\t")
            if len(fields) != 7:
                continue
            law, _, rust, file, lo, hi, _ = fields
            path = repo_path(target, file)
            # #law_coverage prints each law before what it reaches.
            if rust.endswith(f"::laws::{law}") and path and is_lawful(path):
                key = (path, law)
                if key in spans:
                    sys.exit(f"{law} of {path} appears twice")
            if key is None or key[1] != law:
                sys.exit(f"{tsv}: a row of {law} precedes the law's own row")
            spans[key][path].update(range(int(lo), int(hi) + 1))
    return spans


def count(files):
    """Lines by role, plus "production" and "outside"."""
    lines = collections.Counter({r: 0 for r in (*ROLES, "production", "outside")})
    for path, spans in files.items():
        if path is None:
            lines["outside"] += len(spans)
        elif is_lawful(path):
            lines[role(path)] += len(spans)
        else:
            lines["production"] += len(spans)
    return lines


def percents(parts):
    """Whole percentages of `parts` that sum to 100, by largest remainder."""
    total = sum(parts)
    if not total:
        return [0] * len(parts)
    exact = [100 * p / total for p in parts]
    out = [int(e) for e in exact]
    for i in sorted(range(len(parts)), key=lambda i: out[i] - exact[i])[: 100 - sum(out)]:
        out[i] += 1
    return out


def doc_line(indent, lines):
    """The generated last line of a law's doc comment, from its lines by role."""
    groups = [sum(lines[r] for r in roles) for roles in GROUPS.values()]
    shares = percents([*groups, lines["production"]])
    total = sum(groups) + lines["production"]
    split = ", ".join(f"{name} {p}%" for name, p in zip(GROUPS, shares))
    return f"{indent}/// Depends {sum(shares[:-1])}% on lawful code ({split}) of {total} lines.\n"


def doc_comment(path, law):
    """Where the doc comment of a law is: the path of its file, the lines of the file, the index
    of the first line of the comment and the index after its last, which is that of the law's
    attributes or of its fn. Exits unless the file defines the law once, with a doc comment."""
    full = os.path.join(ROOT, path)
    text = open(full).readlines()
    sig = re.compile(rf"^\s*(pub(\([^)]*\))?\s+)?(const\s+)?fn {re.escape(law)}\b")
    starts = [i for i, line in enumerate(text) if sig.match(line)]
    if len(starts) != 1:
        sys.exit(f"{path}: expected one definition of {law}, found {len(starts)}")
    end = starts[0]
    while end > 0 and text[end - 1].lstrip().startswith("#["):
        end -= 1
    start = end
    while start > 0 and text[start - 1].lstrip().startswith("///"):
        start -= 1
    if start == end:
        sys.exit(f"{path}: {law} has no doc comment")
    return full, text, start, end


def update(path, law, lines, write):
    """Set the law's last doc line; returns whether it already held that line."""
    full, text, _, i = doc_comment(path, law)
    indent = re.match(r"^\s*", text[i - 1]).group(0)
    line = doc_line(indent, lines)
    if MARKER.match(text[i - 1]):
        if text[i - 1] == line:
            return True
        text[i - 1] = line
    else:
        text.insert(i, line)
    if write:
        open(full, "w").writelines(text)
    return False


def main():
    """Report how much of what each law runs is lawful code, and write or check the doc lines."""
    parser = argparse.ArgumentParser()
    parser.add_argument("--laws", nargs="+", required=True, metavar="TARGET=TSV")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="update the laws' doc comments")
    mode.add_argument("--check", action="store_true", help="fail if a doc comment is stale")
    args = parser.parse_args()

    spans = lines_by_law(args.laws)
    stale = []
    columns = (*ROLES, "production", "outside")
    print("Source lines each law runs, by role; % is the lawful share of the repository's lines.")
    print(f"{'law':<42}" + "".join(f" {c[:10]:>10}" for c in columns) + f" {'%':>6}  file")
    totals = collections.Counter()
    for (path, law), files in sorted(spans.items()):
        lines = count(files)
        totals.update(lines)
        trusted = sum(lines[r] for r in ROLES)
        total = trusted + lines["production"]
        percent = 100 * trusted / total if total else 0
        print(f"{law:<42}" + "".join(f" {lines[c]:>10}" for c in columns)
              + f" {percent:>5.1f}%  {path}")
        if args.write or args.check:
            if not update(path, law, lines, args.write):
                stale.append(f"{path}: {law}")
    trusted = sum(totals[r] for r in ROLES)
    total = trusted + totals["production"]
    print(f"{'all ' + str(len(spans)) + ' laws':<42}" + "".join(f" {totals[c]:>10}" for c in columns)
          + f" {100 * trusted / total if total else 0:>5.1f}%")
    if stale:
        print(f"{'updated' if args.write else 'stale'} doc comments: {len(stale)}")
        for s in stale:
            print(f"  {s}")
        if args.check:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
