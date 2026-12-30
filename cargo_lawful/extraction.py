"""Charon and Aeneas on a package: the options, the drops that are verified, and the generated Lean."""

import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from . import drops
from .config import AENEAS, capped_rustflags, features, IGNORED, SILENCE, silence
from .term import attempt, Failure, Progress, run, session, status
from .store import files, fingerprint, save
from .tools import tools_paths
from .patterns import simple_pattern, STD, warn_unmatched
from .models import build_models

def extraction_root(root, out, cfg):
    """The workspace to run Charon in: root, or, when cfg (the package's, package_cfg) silences tracing, a
    view of root whose [patch] replaces tracing by a copy of its locked version without events. The view
    links to the files of root, and its Cargo.lock differs only by the source of tracing, so --locked
    still checks the versions."""
    if not cfg.get("silence"):
        return root
    metadata = json.loads(run(root, "cargo", "metadata", "--locked", "--format-version", "1", capture=True))
    found = [p for p in metadata["packages"]
             if p["name"] == "tracing" and (p["source"] or "").startswith("registry+")]
    if len(found) != 1:
        raise ValueError(f"{SILENCE} needs exactly one version of tracing from a registry in Cargo.lock, "
                         f"which has {len(found)}")
    source, copy = Path(found[0]["manifest_path"]).parent, out / "tracing"
    if copy.exists():
        shutil.rmtree(copy)
    # The copy keeps the times of the files, on which Cargo decides what to compile again.
    shutil.copytree(source, copy)
    macros = source / "src/macros.rs"
    text = silence(macros.read_text())
    (copy / "src/macros.rs").unlink()
    (copy / "src/macros.rs").write_text(text)
    os.utime(copy / "src/macros.rs", ns=(macros.stat().st_atime_ns, macros.stat().st_mtime_ns))

    lock, count = re.subn(r'(^name = "tracing"\nversion = ".*"\n)source = .*\n(?:checksum = .*\n)?', r"\1",
                          (root / "Cargo.lock").read_text(), flags=re.M)
    if count != 1:
        raise ValueError("Cargo.lock has an unexpected entry for tracing")
    manifest, patch = (root / "Cargo.toml").read_text(), f"tracing = {{ path = {json.dumps(str(copy))} }}\n"
    header = "[patch.crates-io]\n"
    manifest = manifest.replace(header, header + patch, 1) if "\n" + header in manifest else \
        f"{manifest}\n{header}{patch}"

    view = out / "workspace"
    if view.exists():
        shutil.rmtree(view)
    view.mkdir(parents=True)
    # Cargo also reads the .cargo/config.toml of the directories above, so root's when out is in root.
    skipped = {*IGNORED, "Cargo.toml", "Cargo.lock", *([".cargo"] if out.is_relative_to(root) else [])}
    for path in root.iterdir():
        if path.name not in skipped and not out.is_relative_to(path):
            (view / path.name).symlink_to(path, target_is_directory=path.is_dir())
    (view / "Cargo.toml").write_text(manifest)
    (view / "Cargo.lock").write_text(lock)
    return view


def assumed_laws(entry):
    """The trait laws of the assumed traits of the laws, as pairs of a trait and a method."""
    return sorted({(trait, trait_law) for module in entry.get("laws", [])
                   for trait, found in module["assumes"].items() for trait_law in found})


def law_includes(entry):
    """The modules of the lawful and assumed traits defined in other crates, whose provided methods
    are the trait laws: Charon translates the bodies of foreign items only when included."""
    local = entry["crate"] + "::"
    traits = [i["trait"] for i in entry["impls"]] + [trait for trait, _ in assumed_laws(entry)]
    return sorted({f"--include={trait.rsplit('::', 1)[0]}::*" for trait in traits
                   if "::" in trait and not trait.startswith(local)})


def implied_opaque(cfg):
    """An abstracted function is opaque: -abstract-externals PATTERN implies --opaque of PATTERN,
    with _ for each implementation block, as Charon does not parse every pattern of Aeneas."""
    names = cfg["aeneas"]
    return [f"--opaque={simple_pattern(names[i + 1])}" for i, a in enumerate(names[:-1])
            if a == "-abstract-externals"]


def charon_options(cfg, package, entry, models, derived):
    """The options of Charon on a package, after --dest-file: start from its lawful
    implementations, contracts, modules of laws and what the laws assume, with the options of
    lawful.toml (cfg is the package's, package_cfg) and the derived ones."""
    starts = sorted({f"--start-from={{impl {i['trait']} for _}}" for i in entry["impls"]})
    starts += [f"--start-from={c}" for c in entry.get("contracts", [])]
    starts += [f"--start-from={m['module']}" for m in entry.get("laws", [])]
    # No law calls what it assumes, but the statement of its theorem names it.
    starts += [f"--start-from={trait}::{trait_law}" for trait, trait_law in assumed_laws(entry)]
    return [*starts, *law_includes(entry), *implied_opaque(cfg), *models, *cfg["charon"],
            *derived, "--", "--locked", "--lib", "-p", package["name"], *features(cfg, package)]


def verified_drops(root, out, cfg, package, llbc, models, entry_name=None):
    """The options that make Aeneas translate the drops of some types as nothing: the types of llbc
    whose implementation of Drop drops.py verifies, on a translation of these implementations with
    the bodies of everything that they call."""
    crate = drops.Destructors(json.loads(llbc.read_bytes())["translated"])

    dropped = {n: path for n in crate.drop_impls() if n in crate.types and (path := crate.type_path(n))
               and path.split("::")[0] not in STD}
    if not dropped:
        return []
    # The types whose drops these may run: the crate may lack their implementations of Drop.
    arguments = {n: crate.type_path(n) for n in drops.arguments(crate, {
        n: range(len(crate.types[n]["generics"]["types"])) for n in dropped})}
    key = package["name"], *sorted(dropped.values()), None, *sorted({*arguments.values()} - {None})
    if key not in session.drops:
        progress = Progress("Verifying")

        def translate(starts):
            path = out / "drops.llbc"
            path.unlink(missing_ok=True)
            # Charon may fail on some bodies: the drops that run them stay unverified.
            attempt(extraction_root(root, out, cfg), tools_paths(cfg)[0], "cargo", "--preset=aeneas", "--dest-file", path,
                "--extract-opaque-bodies", *starts, *models, "--", "--locked", "--lib", "-p", package["name"],
                *features(cfg, package),
                CARGO_TARGET_DIR=out / "cache/charon", RUSTFLAGS=capped_rustflags(), progress=progress)
            return json.loads(path.read_bytes())["translated"] if path.exists() else None

        session.drops[key] = drops.verdicts(translate, dropped.values(), {*arguments.values()} - {None})
        progress.clear()
    results, missing = session.drops[key], drops.Unverified("it is not translated")
    found = {n: results[path] for n, path in arguments.items() if path in results}
    found |= {n: results.get(path, missing) for n, path in dropped.items()}
    pure = {n: result for n, result in found.items() if not isinstance(result, Exception)}
    # An argument that its path does not tell may implement Drop.
    known = {n: path is None or path in results for n, path in arguments.items()}
    while unsafe := drops.unsafe_instances(crate, pure, known):
        del pure[number := min(unsafe)]
        found[number] = drops.Unverified("the crate uses it with a type whose drop may have an effect")
    verified_list, kept_list = [], []
    for number, path in sorted(dropped.items(), key=lambda item: item[1]):
        if number in pure:
            status("Verified", f"the drop of {path} has no effect")
            verified_list.append(dict(type=path, dropped_params=sorted(pure[number])))
        else:
            # Aeneas translates the code of the drop, or rejects it.
            status("Kept", f"the drop of {path}, which may have an effect: {found[number]}")
            kept_list.append(dict(type=path, reason=str(found[number])))
    if entry_name is not None:
        save(out / "drops" / f"{entry_name}.json", dict(verified=verified_list, kept=kept_list))
    return [option for n, path in dropped.items() if n in pure for option in ("-assume-pure-drop", path)]




def extract(root, out, cfg, package, entry, derived=()):
    """Charon and Aeneas on the production crate, starting from its lawful implementations, with
    the options of lawful.toml and the derived ones."""
    charon, aeneas = tools_paths(cfg)
    lib = entry["lib"]
    models = build_models(root, out, cfg, package["name"])
    progress = Progress("Extracting")
    stage = Path(tempfile.mkdtemp(dir=out))
    kept = out / f"{package['crate']}.llbc"
    kept.unlink(missing_ok=True)
    (out / "aeneas.log").unlink(missing_ok=True)
    try:
        llbc = stage / f"{package['crate']}.llbc"
        code, output = attempt(
            extraction_root(root, out, cfg), charon, "cargo", "--preset=aeneas", "--dest-file", llbc,
            *charon_options(cfg, package, entry, models, derived),
            CARGO_TARGET_DIR=out / "cache/charon", RUSTFLAGS=capped_rustflags(),
            progress=progress, span=(0.0, 0.7))
        (out / "charon.log").write_text(output)
        # The translation, for running Aeneas by hand on it and for init to diagnose.
        if llbc.exists():
            shutil.copyfile(llbc, kept)
            entry_llbc = out / "llbc" / f"{entry['package']}.llbc"
            entry_llbc.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(llbc, entry_llbc)
        if code:
            progress.clear()
            raise Failure(f"Charon failed on {package['name']} (exit {code})", output)
        progress.clear()
        warn_unmatched(cfg, kept)
        # Aeneas still writes the files when it fails to translate a body, which it replaces
        # with sorry: install them and report the failure, so that it stays visible.
        drops_file = out / "drops" / f"{entry['package']}.json"
        drops_file.unlink(missing_ok=True)
        code, output = attempt(
            root, aeneas, *AENEAS, *cfg["aeneas"],
            *verified_drops(root, out, cfg, package, llbc, models, entry["package"]), "-dest", stage,
            "-subdir", f"{lib}/Gen", llbc, progress=progress, span=(0.7, 1.0))
        (out / "aeneas.log").write_text(output)
        generated = stage / lib / "Gen"
        if code and not (generated / "Types.lean").exists():
            progress.clear()
            raise Failure(f"Aeneas failed on {package['name']} (exit {code}) and wrote no extraction", output)
        target = out / "gen" / entry["package"]
        if target.exists():
            shutil.rmtree(target)
        target.mkdir(parents=True)
        for name in ("Types", "Funs"):
            shutil.copyfile(generated / f"{name}.lean", target / f"{name}.lean")
        # Aeneas declares the items it neither extracts nor models as axioms in templates. They
        # become opaque constants, which Lean does not count as axioms: proofs hold for every
        # definition of them, so these files trust nothing.
        for name in ("TypesExternal", "FunsExternal"):
            template = generated / f"{name}_Template.lean"
            if template.exists():
                text = template.read_text()
                text = re.sub(r"^-- This is a template file: .*$",
                              "-- Written by cargo lawful from the template of Aeneas: each axiom is an opaque constant.",
                              text, flags=re.M)
                text = re.sub(r"^axiom( |$)", r"noncomputable opaque\1", text, flags=re.M)
                (target / f"{name}.lean").write_text(text)
    finally:
        shutil.rmtree(stage, ignore_errors=True)
    progress.clear()
    if code:
        raise Failure(f"Aeneas failed on {package['name']} (exit {code}); see {target}", output)
    status("Extracted", entry["package"])
    return fingerprint(target, files(target))
