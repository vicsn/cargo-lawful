"""Building the proofs, the verdict on each trait law and law, and the goals of a package without proofs."""

import json
import os
from pathlib import Path
import re
import shutil

from .term import Progress, run, session, show_failure, status, stream
from .patterns import hints
from .lean import lean_name, project

ROSTER = re.compile(r"lawful roster: (\[.*\])")


def roster(lean, entry, verb="Scaffolding"):
    """The implementations and trait laws that #check_lawful will require, from the extraction."""
    progress = Progress(verb)
    run(lean, "lake", "build", "LawfulCheck.Roster", f"{entry['lib']}.Gen.Funs",
        progress=progress)
    progress.clear()
    script = lean / f"Roster{entry['lib']}.lean"
    script.write_text(f"import LawfulCheck.Roster\nimport {entry['lib']}.Gen.Funs\n"
                      f"#lawful_roster {entry['crate']}\n")
    try:
        output = run(lean, "lake", "lean", script.name, capture=True)
    finally:
        script.unlink()
    return json.loads(ROSTER.search(output).group(1))


CONTRACTS = re.compile(r"lawful contracts: (\[.*\])")
# The budget of each generated theorem: lawful_auto splits and steps through whole programs.
HEARTBEATS = "set_option maxHeartbeats 1000000 in"


def contracts_of(lean, entry):
    """The contracts of the extraction: their Lean names, and whether contract_spec% states a step
    spec of each."""
    progress = Progress("Scaffolding")
    run(lean, "lake", "build", "LawfulCheck.Contract", f"{entry['lib']}.Gen.Funs", progress=progress)
    progress.clear()
    script = lean / f"Contracts{entry['lib']}.lean"
    script.write_text(f"import LawfulCheck.Contract\nimport {entry['lib']}.Gen.Funs\n"
                      f"#lawful_contracts {entry['crate']}\n")
    try:
        output = run(lean, "lake", "lean", script.name, capture=True)
    finally:
        script.unlink()
    return json.loads(CONTRACTS.search(output).group(1))


def contracts_module(entry, groups, body, spec, prefix=None):
    """The text of Contracts.lean and the line of each theorem holds: for each group of contracts,
    the theorem holds of each, whose proof is body(contract), then the step spec of each for which
    spec(contract). After prefix, the text of an existing Contracts.lean, if given. Each group is
    proved with the specs of the groups before it only, as lawful_auto proved it."""
    lines = (prefix.rstrip("\n").split("\n") + [""]) if prefix is not None else [
        "import LawfulCheck.Auto", "import LawfulCheck.Contract", f"import {entry['lib']}.Gen.Funs",
        "", "-- Written by cargo lawful: prove each contract, replacing skip. A proved contract",
        "-- is a step spec of the function it calls first, for the contracts after it and the trait laws.", ""]
    at = {}
    for group in groups:
        for c in group:
            at[len(lines) + 2] = c
            lines += [HEARTBEATS, f"theorem {c}.holds : law% {c} := by", f"  {body(c)}", ""]
        for c in group:
            if spec(c):
                lines += [f"@[step] theorem {c}.spec : contract_spec% {c} := by",
                          f"  contract_spec_of {c}.holds", ""]
    return "\n".join(lines), at


def trial_build(root, out, cfg, entry, name, text, keep=(), extra=None):
    """Builds the module name with text beside the files keep of the proofs and the files extra
    (name to text), and returns the Lean output."""
    proofs = out / entry["proofs"] if not Path(entry["proofs"]).is_absolute() else Path(entry["proofs"])
    trial = out / "scaffold"
    shutil.rmtree(trial, ignore_errors=True)
    trial.mkdir()
    for k in keep:
        if (proofs / k).exists():
            shutil.copyfile(proofs / k, trial / k)
    for other, content in (extra or {}).items():
        (trial / other).write_text(content)
    (trial / f"{name}.lean").write_text(text)
    lean = project(root, out, cfg, [dict(entry, proofs=str(trial))])
    progress = Progress("Trying lawful_auto")
    _, output = stream(lean, ["lake", "build", f"{entry['lib']}.{name}"], dict(os.environ), progress)
    progress.clear()
    shutil.rmtree(trial)
    return output


def closed(output, name, at):
    """The goals of the module name, whose theorems start at the lines at, that a build closed:
    none if the build failed outside of them."""
    open_lines = {int(n) for n in re.findall(rf"{name}\.lean:(\d+):\d+: declaration uses .sorry", output)}
    errors = [int(n) for n in re.findall(rf"error: [^\n]*?{name}\.lean:(\d+):\d+", output)]
    # An error is on the line of a theorem, of its set_option or of its proof.
    open_lines |= {n + d for n in errors for d in (-1, 0, 1)}
    if name not in output or not all(any(n + d in at for d in (-1, 0, 1)) for n in errors):
        return set()
    return {at[n] for n in at if n not in open_lines}


def scaffold_contracts(root, out, cfg, entry):
    """Contracts.lean, with the theorem of every contract, or the theorems of the contracts that an
    existing Contracts.lean lacks, after it. lawful_auto is tried on each, again and again while it
    closes more: a closed contract is a step spec for the others. Returns the text the trait laws are
    tried with, or None when there is nothing to add."""
    proofs = out / entry["proofs"] if not Path(entry["proofs"]).is_absolute() else Path(entry["proofs"])
    existing = (proofs / "Contracts.lean").read_text() if (proofs / "Contracts.lean").exists() else None
    (out / "empty").mkdir(exist_ok=True)
    found = contracts_of(project(root, out, cfg, [dict(entry, proofs=str(out / "empty"))]), entry)
    if existing is not None:
        found = [c for c in found if f"{c['contract']}.holds" not in existing]
        if not found:
            return None
    contracts = [c["contract"] for c in found]
    has_spec = {c["contract"] for c in found if c["spec"]}
    rounds = []
    while True:
        proved = [c for r in rounds for c in r]
        rest = [c for c in contracts if c not in proved]
        text, at = contracts_module(entry, rounds + [rest],
                                    lambda c: "lawful_auto" if c in proved else "first | lawful_auto | sorry",
                                    lambda c: c in proved and c in has_spec, existing)
        new = [c for c in rest if c in closed(trial_build(root, out, cfg, entry, "Contracts", text),
                                              "Contracts", at)]
        if not new:
            break
        rounds.append(new)
    proved = [c for r in rounds for c in r]
    groups = rounds + [[c for c in contracts if c not in proved]]
    text, _ = contracts_module(entry, groups, lambda c: "lawful_auto" if c in proved else "skip",
                               lambda c: c in has_spec, existing)
    proofs.mkdir(parents=True, exist_ok=True)
    (proofs / "Contracts.lean").write_text(text)
    # What the trait laws may use while the open contracts are unproved: the specs of the proved ones.
    trial, _ = contracts_module(entry, groups, lambda c: "lawful_auto" if c in proved else "sorry",
                                lambda c: c in proved and c in has_spec, existing)
    status("Scaffolded", f"{len(contracts) - len(proved)} open contracts in {proofs / 'Contracts.lean'}, "
           f"{len(proved)} closed by lawful_auto")
    return trial


def holds_module(entry, goals, body):
    """The text of Holds.lean with one theorem per goal, whose proof is body(goal), and the line of
    each theorem. A goal is (namespace, name, statement): a trait law of an implementation, in the
    namespace of the implementation, or a law, in the namespace of its module."""
    lines = ["import LawfulCheck.Auto", "import LawfulCheck.Check", f"import {entry['lib']}.Gen.Funs",
             *([f"import {entry['lib']}.Contracts"] if entry.get("contracts") else []),
             "", "-- Written by cargo lawful: prove each trait law and law, replacing skip.", ""]
    at = {}
    for ns in dict.fromkeys(g[0] for g in goals):
        lines += [f"namespace {ns}", ""]
        for goal in goals:
            if goal[0] == ns:
                at[len(lines) + 2] = goal
                lines += [HEARTBEATS, f"theorem {goal[1]}.holds : {goal[2]} := by",
                          f"  {body(goal)}", ""]
        lines += [f"end {ns}", ""]
    return "\n".join(lines), at


def scaffold(root, out, cfg, entry, contracts=None):
    """Goals for every trait law of every implementation and every law, for a package without proofs
    yet. Each is first tried with lawful_auto: the goals it closes are proved, the others are left
    open."""
    proofs = out / entry["proofs"] if not Path(entry["proofs"]).is_absolute() else Path(entry["proofs"])
    (out / "empty").mkdir(exist_ok=True)
    lean = project(root, out, cfg, [dict(entry, proofs=str(out / "empty"))])
    goals = [(found["instance"], trait_law, f"lawful% {found['instance']} {trait_law}")
             for found in (roster(lean, entry) if entry["impls"] else []) for trait_law in found["trait_laws"]]
    goals += [(lean_name(m["module"]), c, f"law% {c}")
              for m in entry.get("laws", []) for c in m["laws"]]
    text, at = holds_module(entry, goals, lambda _: "first | lawful_auto | sorry")
    # A goal is open when its theorem uses sorry or has an error (on its line or its proof's). An
    # error elsewhere leaves every goal open. The proved contracts are step specs.
    extra = {"Contracts.lean": contracts} if contracts else None
    proved = closed(trial_build(root, out, cfg, entry, "Holds", text,
                                keep=[] if contracts else ["Contracts.lean"], extra=extra), "Holds", at)
    text, _ = holds_module(entry, goals, lambda goal: "lawful_auto" if goal in proved else "skip")
    proofs.mkdir(parents=True, exist_ok=True)
    (proofs / "Holds.lean").write_text(text)
    status("Scaffolded", f"{len(goals) - len(proved)} open goals in {proofs / 'Holds.lean'}, "
           f"{len(proved)} closed by lawful_auto")


def prove(root, out, cfg, entries, law=None, module=None):
    """Build the proofs of each entry and report every implementation and law, or only law.
    The entries are built one by one, so that the proofs of one that fail leave the verdicts of
    the others. With module, build only that module of the proofs, which checks no law."""
    lean = project(root, out, cfg, entries)
    for entry in entries:
        native_axioms(Path(entry["proofs"]))
    failures = [e["package"] for e in entries if not prove_entry(lean, e, law, module)]
    if failures:
        raise ValueError("the Lean build failed or a proof uses sorry"
                         + (f": {', '.join(failures)}" if len(entries) > 1 else ""))


NATIVE = re.compile(r"\b(bv_decide|native_decide)\b")


def native_axioms(proofs):
    """Warn of the tactics whose proofs rest on an axiom of their own: each module builds with
    them, and the check of a trait law or a law that uses the theorem rejects it only at the end."""
    for path in sorted(proofs.rglob("*.lean")) if proofs.is_dir() else []:
        if "Gen" in path.relative_to(proofs).parts:
            continue
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if found := NATIVE.search(line.split("--", 1)[0]):
                status("Warning", f"{path}:{number} uses {found[1]}, which adds an axiom: the check "
                       "rejects a trait law or a law whose proof depends on it. Use decide, or prove the "
                       "fact by its bits", "1;33")


def prove_entry(lean, entry, law, module):
    """Build the proofs of one entry, or one module of them, and print the verdict on each
    implementation and law: Proved, Failed when the errors name it, Unchecked otherwise. Whether
    the build succeeded."""
    entries = [entry]
    target = f"{entry['lib']}.{module}" if module else entry["lib"]
    progress = Progress("Proving")
    code, output = stream(lean, ["lake", "build", target], dict(os.environ), progress)
    progress.clear()
    failed = bool(code or re.search(r"declaration uses .sorry|^error", output, re.M))
    errors = "\n".join(re.findall(
        r"^(?:error|warning: .*declaration uses .sorry).*(?:\n(?![✔✖⣿]|info:|warning:|error:|Build ).*)*",
        output, re.M))
    # One line per implementation, from the roster the root module prints before #check_lawful.
    # When a proof module fails to build, the root module does not run: take the roster from the
    # extraction, and blame the implementations named in the files with errors.
    found_all = [i for m in ROSTER.findall(output) for i in json.loads(m)]
    blame = errors
    if failed and not found_all:
        for entry in [e for e in entries if e["impls"]]:
            try:
                found_all += roster(lean, entry, verb="Proving")
            except ValueError:
                pass
        for path in set(re.findall(r"^error: ([^:\n]+\.lean):\d+", output, re.M)):
            if (lean / path).is_file():
                blame += "\n" + (lean / path).read_text()
    listed = set()
    if module and not failed:
        status("Built", f"{target}: its proofs build, which checks no law; run prove without --module")
        return True
    for found in found_all:
        inst = found["instance"]
        if not found["trait_laws"] or inst in listed:
            continue
        listed.add(inst)
        trait = found["trait"].split(".")[-1]
        for_type = inst.split(".Insts.")[0].replace(".", "::") if ".Insts." in inst else inst
        line = f"{trait} for {for_type}"
        if not failed:
            status("Proved", line)
        elif inst in blame:
            status("Failed", line, "1;31")
        else:
            status("Unchecked", line, "1;33")
    # One line per law. #check_laws names the law it rejects; a proof that does not build
    # names it in its theorem.
    for entry in entries:
        for found in entry.get("laws", []):
            for c in found["laws"]:
                listed.add(f"{found['module']}::{c}")
                line = f"law {found['module']}::{c}"
                if law and law not in (c, f"{found['module']}::{c}"):
                    continue
                if not failed:
                    status("Proved", line)
                elif f"{lean_name(found['module'])}.{c}" in blame or f" {c}.holds" in blame:
                    status("Failed", line, "1;31")
                else:
                    status("Unchecked", line, "1;33")
    if failed:
        if not listed:
            for entry in entries:
                status("Failed", f"the proofs of {entry['package']} do not build", "1;31")
        if not session.verbose:
            show_failure(errors or output)
        hints(output)
    return not failed
