"""The Lake project that checks the proofs against the extraction."""

import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import tomllib

from .config import CHECKER
from .term import Progress, run
from .store import copytree

def packages_dir():
    """Where Lake keeps the checker's dependencies (Aeneas, Mathlib), shared by every workspace
    and keyed by the checker's manifest, so that each is fetched and built once."""
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    key = hashlib.sha256((CHECKER / "lake-manifest.json").read_bytes()).hexdigest()[:16]
    return cache / "cargo-lawful" / "lake" / key / "packages"


def project(root, out, cfg, entries):
    """Assemble the Lake project: the bundled checker, the models, each package's proofs and
    fresh extraction, and a root module per package that runs #check_lawful, #check_contracts and
    #check_laws on what the package has."""
    lean = out / "lean"
    lean.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(CHECKER / "lean-toolchain", lean / "lean-toolchain")
    copytree(CHECKER, lean / "checker")
    requires = [("lawful_check", "checker")]
    if "lean-models" in cfg:
        models = root / cfg["lean-models"]
        copytree(models, lean / "models")
        name = tomllib.loads((models / "lakefile.toml").read_text())["name"]
        requires.append((name, "models"))
    libs = []
    for entry in entries:
        lib = entry["lib"]
        libs.append(lib)
        modules = lean / lib
        proofs = out / entry["proofs"] if not Path(entry["proofs"]).is_absolute() else Path(entry["proofs"])
        copytree(proofs, modules)
        if (modules / "Gen").exists():
            shutil.rmtree(modules / "Gen")
        shutil.copytree(out / "gen" / entry["package"], modules / "Gen")
        imports = sorted({".".join((lib, *p.relative_to(modules).with_suffix("").parts))
                          for p in modules.rglob("*.lean")})
        (lean / f"{lib}.lean").write_text(
            "-- Written by cargo lawful.\nimport LawfulCheck.Check\n"
            "import LawfulCheck.Contract\nimport LawfulCheck.Roster\n"
            + "".join(f"import {m}\n" for m in imports) + "\n"
            + (f"#lawful_roster {entry['crate']}\n#check_lawful {entry['crate']}\n"
               if entry["impls"] else "")
            + (f"#check_contracts {entry['crate']}\n" if entry.get("contracts") else "")
            + "".join(f"#check_laws {lean_name(m['module'])}\n" for m in entry.get("laws", [])))
    lakefile = ['name = "lawful"', f"defaultTargets = {json.dumps(libs)}",
                f"packagesDir = {json.dumps(str(packages_dir()))}", ""]
    for name, path in requires:
        lakefile += ["[[require]]", f'name = "{name}"', f'path = "{path}"', ""]
    for lib in libs:
        lakefile += ["[[lean_lib]]", f'name = "{lib}"', ""]
    (lean / "lakefile.toml").write_text("\n".join(lakefile))
    resolve_dependencies(lean, "\n".join(lakefile[2:3] + [f"{n}={p}" for n, p in requires]))
    return lean


def resolve_dependencies(lean, requires):
    """Have Lake resolve the pinned dependencies from the checker's manifest, when the project has
    no manifest of them or the pins or the requirements changed since. Lake then writes the
    packages that every workspace shares, their Git configuration and the first build of the
    library of Aeneas: one process at a time does so, under a lock. A project whose manifest is
    current only reads them, and builds beside the others."""
    manifest, stamp = lean / "lake-manifest.json", lean / ".resolved"
    shared = packages_dir().parent
    key = hashlib.sha256((CHECKER / "lake-manifest.json").read_bytes() + requires.encode()).hexdigest()
    if manifest.exists() and stamp.exists() and stamp.read_text() == key and (shared / "built").exists():
        return
    stamp.unlink(missing_ok=True)
    manifest.unlink(missing_ok=True)
    shared.mkdir(parents=True, exist_ok=True)
    progress = Progress("Resolving")
    try:
        with (shared / "lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            run(lean, "lake", "update", progress=progress, span=(0.0, 0.2))
            if not (shared / "built").exists():
                run(lean, "lake", "build", "LawfulCheck", progress=progress, span=(0.2, 1.0))
                (shared / "built").touch()
    finally:
        progress.clear()
    stamp.write_text(key)


def lean_name(path):
    """The Lean name Aeneas gives the Rust path."""
    return path.replace("::", ".")


def extraction_project(root, out, cfg, entries):
    """The Lake project of the extraction of entries alone, without proofs: what the reports over
    an extraction read."""
    empty = out / "empty"
    empty.mkdir(exist_ok=True)
    return project(root, out, cfg, [dict(e, proofs=str(empty)) for e in entries])


def lean_report(lean, lib, module, command):
    """Run a command of the checker's module LawfulCheck.<module> on the extraction of the library
    lib, and return what it prints."""
    driver = lean / f"{module}.lean"
    driver.write_text(f"import {lib}.Gen.Funs\nimport LawfulCheck.{module}\n{command}\n")
    return run(lean, "lake", "lean", driver.name, capture=True)


def model_file(models, rust, file):
    """The file of the Rust item rust as the reports name it. The path of a file of a model is
    relative to the model crate: keep it apart from the workspace, which may also have a file of
    that name, as /models/<crate>/<path>."""
    crate = rust.split("::", 1)[0]
    return f"/models/{crate}/{file}" if crate in models and not Path(file).is_absolute() else file

