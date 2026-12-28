"""The models of dependencies in safe Rust that Charon swaps in."""

import hashlib
import os
from pathlib import Path
import tempfile
import tomllib

from .config import CONFIG, FEATURES, satisfies
from .term import Progress, run, status
from .store import files, fingerprint
from .tools import tools_paths

def with_models(cfg, directories):
    """Use the models of directories (--models, repeatable) instead of the model directories of
    lawful.toml."""
    if not directories:
        return cfg
    for directory in directories:
        if not directory.is_dir():
            raise ValueError(f"--models: {directory} is not a directory")
    cfg["models"] = [dict(path=str(d.resolve())) for d in directories]
    return cfg


def describe_models(source):
    """A model directory as a message names it: its path, or its repository and commit."""
    return source["path"] if "path" in source else f"{source['git']} at {source['rev']}"


def model_crates(cfg):
    """The crates that the model directories model, once resolved."""
    return [c for source in cfg["models"] for c in source["crates"]]


def locked_versions(root):
    """The versions that Cargo.lock locks of each package, by name."""
    lock = tomllib.loads((root / "Cargo.lock").read_text())
    locked = {}
    for package in lock.get("package", []):
        locked.setdefault(package["name"], []).append(package["version"])
    return locked


def resolve(root, metadata, cfg):
    """Fill in what lawful.toml leaves out: the features named lawful of the
    workspace's packages, and, for each model directory that does not list its crates, the crates
    whose model there covers every version the workspace locks. Two directories must not model
    the same crate: Charon would swap in either."""
    if cfg["features"] is None:
        cfg["features"] = sorted({f for p in metadata["packages"] for f in p["features"]
                                  if f in FEATURES})
    if cfg["models"] is None:
        cfg["models"] = []
    for source in cfg["models"]:
        if "crates" not in source:
            source["crates"] = available_models(root, source)
    owners = {}
    for source in cfg["models"]:
        for crate in source["crates"]:
            owners.setdefault(crate, []).append(describe_models(source))
    conflicts = {c: o for c, o in sorted(owners.items()) if len(o) > 1}
    if conflicts:
        raise ValueError("more than one model of the same crate: " + "; ".join(
            f"{c} in {', '.join(o)}" for c, o in conflicts.items())
            + f". List crates in each [[models]] of {CONFIG} so that each crate has one model")
    return cfg


def models_root(root, source):
    """The directory of the models of one source, with one crate per model: the directory of path
    (relative to the workspace root) or of a commit of the Git repository git, fetched once into
    the cache; its subdirectory models/ if it has one, as in vicsn/aeneas-models."""
    base = models_checkout(root, source)
    return base / "models" if (base / "models").is_dir() else base


def models_checkout(root, models):
    """The directory of a model source: its path, or a checkout of its commit in the cache, fetched
    once."""
    if "path" in models:
        path = (root / models["path"]).resolve()
        if not path.is_dir():
            raise ValueError(f"{CONFIG}: models.path {path} is not a directory")
        return path
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    key = hashlib.sha256(models["git"].encode()).hexdigest()[:16]
    path = cache / "cargo-lawful" / "models" / f"{key}-{models['rev']}"
    if not (path / ".git").exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        stage = Path(tempfile.mkdtemp(dir=path.parent))
        run(stage, "git", "init", "-q")
        run(stage, "git", "fetch", "-q", "--depth", "1", models["git"], models["rev"])
        run(stage, "git", "-c", "advice.detachedHead=false", "checkout", "-q", "FETCH_HEAD")
        stage.replace(path)
    return path


def model_inputs(root, cfg):
    """What the extraction depends on in the models: of each source, the commit, or the files of
    a path."""
    inputs = []
    for models in cfg["models"]:
        if "git" in models:
            inputs.append(dict(git=models["git"], rev=models["rev"],
                               crates=sorted(models["crates"])))
            continue
        base = models_root(root, models)
        # Charon writes a lock file beside each model.
        inputs.append(dict(path=str(base), crates={c: fingerprint(base / c, [
            p for p in files(base / c) if p.name != "Cargo.lock"])
            for c in sorted(models["crates"])}))
    return inputs


def reachable_versions(lock, package):
    """The versions of every crate that a package of the workspace depends on, by name. A
    workspace may lock several versions of a crate, of which the package uses one."""
    packages = lock.get("package", [])
    by_name = {}
    for p in packages:
        by_name.setdefault(p["name"], []).append(p)
    todo = list(by_name.get(package, []))
    seen, found = set(), {}
    while todo:
        p = todo.pop()
        if (key := (p["name"], p["version"], p.get("source"))) in seen:
            continue
        seen.add(key)
        found.setdefault(p["name"], []).append(p["version"])
        for dependency in p.get("dependencies", []):
            # "name", "name version" if the name is ambiguous, or "name version (source)".
            name, *version = dependency.split(" ")
            todo += [d for d in by_name.get(name, []) if not version or d["version"] == version[0]]
    return found


def build_models(root, out, cfg, package=None):
    """Translate each model with Charon, after checking that it models the version of its crate
    that the workspace locks, or that the package uses. Returns the options that make Charon use
    them."""
    chosen = [(models_root(root, source), name) for source in cfg["models"]
              for name in source["crates"]]
    if not chosen:
        return []
    names = [name for _, name in chosen]
    charon, _ = tools_paths(cfg)
    lock = tomllib.loads((root / "Cargo.lock").read_text())
    if package is not None:
        locked = reachable_versions(lock, package)
    else:
        locked = {}
        for p in lock.get("package", []):
            locked.setdefault(p["name"], []).append(p["version"])
    progress = Progress("Modeling")
    options = []
    for done, (base, name) in enumerate(chosen):
        directory = base / name
        manifest = directory / "Cargo.toml"
        if not manifest.is_file():
            raise ValueError(f"no model of {name} in {base}")
        meta = tomllib.loads(manifest.read_text())["package"].get("metadata", {}).get("model", {})
        requirement = meta.get("versions")
        if not requirement:
            raise ValueError(f"the model of {name} does not state the versions it models")
        for version in locked.get(name, []):
            if not satisfies(version, requirement):
                raise ValueError(f"the workspace locks {name} {version}, but its model is of "
                                 f"versions {requirement}")
        llbc = out / "models" / f"{name}.llbc"
        llbc.parent.mkdir(parents=True, exist_ok=True)
        run(directory, charon, "cargo", "--preset=aeneas", "--translate-all-methods",
            "--dest-file", llbc, CARGO_TARGET_DIR=out / "cache/models",
            progress=progress, span=(done / len(names), (done + 1) / len(names)))
        options.append(f"--models={llbc}")
    progress.clear()
    status("Modeled", ", ".join(names))
    return options


def available_models(root, source):
    """The crates of a model directory whose model covers every version the workspace locks."""
    base = models_root(root, source)
    locked = locked_versions(root)
    found = []
    for manifest in sorted(base.glob("*/Cargo.toml")):
        name = manifest.parent.name
        meta = tomllib.loads(manifest.read_text())["package"].get("metadata", {}).get("model", {})
        versions = locked.get(name)
        if versions and meta.get("versions") and all(satisfies(v, meta["versions"]) for v in versions):
            found.append(name)
    return found
