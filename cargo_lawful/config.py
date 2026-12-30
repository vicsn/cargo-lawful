"""The constants of cargo lawful, and lawful.toml: reading it, checking it and what it leaves out."""

import os
from pathlib import Path
import re
import tomllib

# The checkout of cargo lawful: the scripts and the Lean checker are beside this package.
BUNDLE = Path(__file__).resolve().parent.parent

CHECKER = BUNDLE / "lean"
CONFIG = "lawful.toml"
# The version of cargo lawful, which lawful.toml must name: a workspace states the version whose
# behavior its configuration and proofs expect.
VERSION = "0.40.0"
KEYS = {"version", "release", "charon", "aeneas", "features", "models",
        "lean-models", "package", "artifacts", "coverage", "lint"}
# What a table [package.<name>] may set for one package: options added to the workspace's, and
# features instead of the workspace's.
PACKAGE_KEYS = {"charon", "aeneas", "features"}
# Whether the extraction of the package leaves out the events of the crate tracing.
SILENCE = "silence-tracing"
# What a table [package.<name>.part.<part>] sets: the modules of laws, by the end of their path, that
# are extracted apart from the package's others, and the options for them, used instead of the package's.
PART_KEYS = {"laws", "charon", "aeneas"}
MODEL_KEYS = {"path", "git", "rev", "crates"}
# The options of Charon that cargo lawful derives and lawful.toml can not set, with their variants.
DERIVED = ("--exclude", "--start-from")
# The options of Aeneas that lawful.toml can not set: cargo lawful verifies the drops.
DROPS = ("-assume-pure-drop", "-ignore-drop-code")
# The tables that no extraction depends on.
REPORT_KEYS = {"coverage", "lint"}
# The linters, in the order lint runs them.
LINTERS = ("layout", "diff")
# What ends the name of the entry that probe extracts, beside the entry of its package or part.
PROBE = "@probe"
# The name of the extraction that cargo lawful reduce tries beside that of a package.
REDUCE = "@reduce"
# The options every extraction needs: the checker's prelude names the result monad, and production
# implements standard library traits whose Lean models have only some of the methods.
AENEAS = ["-backend", "lean", "-split-files", "-loops-to-rec",
          "-extra-includes", "LawfulCheck.Prelude", "-filter-trait-methods"]
IGNORED = {".git", ".lake", "target", "__pycache__"}
# The defaults of what lawful.toml leaves out: the build of vicsn/aeneas whose Charon has
# --models, and the features that conventionally compile the implementations of the lawful
# traits. Models of dependencies come only from the directories that lawful.toml ([[models]])
# or --models names; cargo lawful pins none.
DEFAULT_RELEASE = "build-rust-models.local"
FEATURES = ("lawful",)
# The module whose functions returning bool are laws, by the end of its path; --laws-module
# names another.
LAWS_MODULE = "lawful::laws"
# The cfg that every compilation of cargo lawful sets (rustdoc and Charon), so that code compiled
# only for the proofs can say #[cfg(lawful)].
LAWFUL_CFG = "--cfg lawful"


# What lawful.toml no longer accepts: the version that removed it, and what to write instead. An
# entry stays for REMOVED_WINDOW minor versions, which a test checks; after that the key is an
# unknown key like any other, and CHANGELOG.md still says what replaced it.
REMOVED_WINDOW = 5
REMOVED = {
    "coverage.models.tested": (
        "0.35.0", "a model that no law proves to match production is a model only, whether a test "
        "compares the two or not. List it in unlinked"),
}


def removed(key):
    """The error for a key of lawful.toml that a recent version removed."""
    since, advice = REMOVED[key]
    return ValueError(f"{CONFIG}: {key} is gone since {since}: {advice}")


def check_table(value, where, required=(), optional=()):
    """Check that value is a table with the required keys and no others than the optional ones. Each
    key is a pair of its name and its type: str, list (of strings) or None."""
    kinds = dict((*required, *optional))
    missing = [key for key, _ in required if not isinstance(value, dict) or key not in value]
    if not isinstance(value, dict) or missing or set(value) - set(kinds):
        raise ValueError(f"{CONFIG}: {where} must be a table with the keys {sorted(k for k, _ in required)}"
                         f" and may have {sorted(k for k, _ in optional)}")
    for key, item in value.items():
        if kinds[key] is str and not (isinstance(item, str) and item):
            raise ValueError(f"{CONFIG}: {key} of {where} must be a string")
        if kinds[key] is list and not (isinstance(item, list) and all(isinstance(i, str) for i in item)):
            raise ValueError(f"{CONFIG}: {key} of {where} must be a list of strings")


def check_reports(cfg):
    """Check the tables [coverage] and [lint], which configure reports about laws and code."""
    coverage = cfg.get("coverage", {})
    check_table(coverage, "[coverage]", optional=[
        ("packages", list), ("exceptions", None), ("refinements", None), ("models", None)])
    entries = dict(
        exceptions=dict(required=[("module", str), ("laws", list), ("reason", str)]),
        refinements=dict(required=[(k, str) for k in ("module", "law", "model", "function")]),
        models=dict(required=[("module", str)],
                    optional=[("unlinked", list), ("helpers", list)]))
    for kind, keys in entries.items():
        listed = coverage.get(kind, [])
        if not isinstance(listed, list):
            raise ValueError(f"{CONFIG}: coverage.{kind} must be an array of tables")
        for entry in listed:
            if kind == "models" and isinstance(entry, dict) and "tested" in entry:
                raise removed("coverage.models.tested")
            check_table(entry, f"[[coverage.{kind}]]", **keys)
    lint = cfg.get("lint", {})
    check_table(lint, "[lint]", optional=[("diff", None)])
    if "diff" in lint:
        check_table(lint["diff"], "[lint.diff]", [("baseline", str)],
                    [("ignored-features", list), ("exempt-crates", list), ("exempt-files", list)])


def config(root, missing_ok=False):
    """The configuration of lawful.toml. With missing_ok, a workspace without one gets the defaults,
    for the commands that serve before there is a law."""
    path = root / CONFIG
    if not path.is_file() and not missing_ok:
        raise ValueError(f"no {CONFIG} at the workspace root {root}")
    cfg = tomllib.loads(path.read_text()) if path.is_file() else dict(version=VERSION)
    unknown = set(cfg) - KEYS
    if unknown:
        raise ValueError(f"unknown keys in {CONFIG}: {sorted(unknown)}")
    if cfg.get("version") != VERSION:
        raise ValueError(f"{CONFIG} names cargo lawful version {cfg.get('version')!r}, "
                         f"this is {VERSION}: set version = \"{VERSION}\" or use that version")
    check_reports(cfg)
    cfg.setdefault("release", DEFAULT_RELEASE)
    if not isinstance(cfg.get("release"), str):
        raise ValueError(f"{CONFIG} must name the build of Charon and Aeneas in release")
    for key in ("charon", "aeneas"):
        cfg.setdefault(key, [])
    # Without features or models, cargo lawful derives them (resolve).
    for key in ("charon", "aeneas", "features"):
        if key in cfg and not all(isinstance(a, str) for a in cfg[key]):
            raise ValueError(f"{CONFIG}: {key} must be a list of strings")
    cfg.setdefault("features", None)
    if not isinstance(cfg.get("artifacts", ""), str):
        raise ValueError(f"{CONFIG}: artifacts must be the path of the directory of the proofs")
    tables = cfg.setdefault("package", {})
    for name, table in tables.items():
        if not isinstance(table, dict) or set(table) - PACKAGE_KEYS - {"part", SILENCE}:
            raise ValueError(f"{CONFIG}: [package.{name}] may set only {sorted({*PACKAGE_KEYS, SILENCE})}, and "
                             "[package.<name>.part.<part>]")
        for part, options in table.get("part", {}).items():
            if (not isinstance(options, dict) or set(options) - PART_KEYS or not options.get("laws")
                    or not re.fullmatch(r"[a-z][a-z0-9_-]*", part)
                    or not all(isinstance(a, str) for key in options for a in options[key])):
                raise ValueError(f"{CONFIG}: [package.{name}.part.{part}] must set laws, and may "
                                 f"set only {sorted(PART_KEYS)}, all lists of strings")
        if not all(isinstance(a, str) for key in PACKAGE_KEYS for a in table.get(key, [])):
            raise ValueError(f"{CONFIG}: the keys of [package.{name}] are lists of strings")
        if not isinstance(table.get(SILENCE, False), bool):
            raise ValueError(f"{CONFIG}: {SILENCE} of [package.{name}] must be true or false")
    for options in [cfg, *tables.values(), *(p for t in tables.values() for p in t.get("part", {}).values())]:
        if given := [a for a in options.get("charon", []) if a.startswith(DERIVED)]:
            raise ValueError(f"{CONFIG}: remove {given[0]}: cargo lawful derives --exclude and "
                             "--start-from, and accepts none")
        # Aeneas also accepts two dashes.
        if given := [a for a in options.get("aeneas", []) if re.sub("^--", "-", a).startswith(DROPS)]:
            raise ValueError(f"{CONFIG}: remove {given[0]}: cargo lawful verifies which drops have no "
                             "effect, and accepts no assumption about them")
    if given := [f for t in [cfg, *tables.values()] for f in t.get("features") or [] if "/" in f]:
        raise ValueError(f"{CONFIG}: {given[0]} is a feature of a dependency, which is not supported. To leave "
                         f"out log events, set {SILENCE} = true in [package.<name>]")
    # [models] is one model directory, [[models]] a list of them; an empty table names none.
    models = cfg.setdefault("models", None)
    if models is None:
        return cfg
    sources = [models] if isinstance(models, dict) else models
    if not isinstance(sources, list):
        raise ValueError(f"{CONFIG}: models must be a table or an array of tables")
    for source in sources:
        if not isinstance(source, dict) or set(source) - MODEL_KEYS:
            raise ValueError(f"{CONFIG}: each models must be a table with keys among "
                             f"{sorted(MODEL_KEYS)}")
        if not source:
            continue
        if ("path" in source) == ("git" in source) or ("git" in source) != ("rev" in source):
            raise ValueError(f"{CONFIG}: each models needs either path, or git and rev")
        crates = source.get("crates", [])
        if not isinstance(crates, list) or not all(isinstance(c, str) for c in crates):
            raise ValueError(f"{CONFIG}: models.crates must be a list of crate names")
    cfg["models"] = [s for s in sources if s]
    return cfg


def package_cfg(cfg, name):
    """The configuration of one package, or of its part <name>.<part>: the options of Charon and
    Aeneas of the workspace and of its table [package.<name>] or [package.<name>.part.<part>],
    the features of the package's table or else of the workspace, and whether to silence tracing."""
    name, _, part = name.partition("@")[0].partition(".")
    table = cfg["package"].get(name, {})
    if part:
        table = dict(table, charon=[], aeneas=[]) | table["part"][part]
    return dict(cfg, charon=cfg["charon"] + table.get("charon", []),
                aeneas=cfg["aeneas"] + table.get("aeneas", []),
                features=table.get("features", cfg["features"]), silence=table.get(SILENCE, False))


def workspace_flags(root):
    """Preserve workspace build flags when setting RUSTFLAGS and RUSTDOCFLAGS for discovery."""
    path = root / ".cargo/config.toml"
    if not path.is_file():
        return
    build = tomllib.loads(path.read_text()).get("build", {})
    for key in ("rustflags", "rustdocflags"):
        flags = build.get(key, [])
        if flags:
            os.environ.setdefault(key.upper(), " ".join(flags) if isinstance(flags, list) else flags)


def rustflags(variable):
    """The flags of the environment variable, with the cfg of cargo lawful."""
    return " ".join(f for f in (os.environ.get(variable, ""), LAWFUL_CFG) if f)


def capped_rustflags():
    """The flags of rustc under rustdoc and Charon: a workspace that denies warnings, such as the
    dead code that only the proofs use, still compiles."""
    return rustflags("RUSTFLAGS") + " --cap-lints warn"


def split_parts(cfg, entry):
    """The entries of a package: one for each part of lawful.toml, whose modules of laws are
    extracted and proved apart in the library <Lib><Part>, after the one that keeps the rest."""
    entries, rest = [], entry["laws"]
    for part, options in cfg["package"].get(entry["cargo"], {}).get("part", {}).items():
        mine = [m for m in rest if any(m["module"].endswith("::" + c) for c in options["laws"])]
        missing = [c for c in options["laws"]
                   if not any(m["module"].endswith("::" + c) for m in mine)]
        if missing:
            raise ValueError(f"[package.{entry['cargo']}.part.{part}] names the modules {missing}, "
                             "which hold no law that another part does not have")
        rest = [m for m in rest if m not in mine]
        entries.append(dict(entry, package=f"{entry['cargo']}.{part}", lib=entry["lib"] + camel(part),
                            impls=[], contracts=[], laws=mine))
    whole = dict(entry, laws=rest)
    return ([whole] if rest or entry["impls"] else []) + entries


def camel(name):
    """The name of a crate or part in CamelCase, as the Lean library of its proofs is named."""
    return "".join(part[:1].upper() + part[1:] for part in re.split(r"[_-]", name) if part)


def packages(root, metadata, selected):
    """The library packages of the workspace that are selected, or all of them, each with its crate
    name and the path of its lib.rs. A selected name that is no library of the workspace is an
    error."""
    members = set(metadata["workspace_members"])
    found = {}
    for package in metadata["packages"]:
        if package["id"] not in members:
            continue
        lib = next((t for t in package["targets"]
                    if {"lib", "rlib", "proc-macro"} & set(t["kind"])), None)
        if lib and "proc-macro" not in lib["kind"]:
            found[package["name"]] = dict(package, crate=lib["name"].replace("-", "_"),
                                          src=lib["src_path"])
    for name in selected or []:
        if name not in found:
            raise ValueError(f"{name} is not a library package of the workspace")
    return [found[n] for n in (selected or sorted(found))]


def features(cfg, package):
    """The --features argument of Cargo for a package: the configured features that it has."""
    enabled = [f for f in cfg["features"] if f in package["features"]]
    return ["--features", ",".join(enabled)] if enabled else []


def silence(macros):
    """The macros of tracing, where event!, which the macros of every level call, expands to nothing: a
    first rule matches all its uses."""
    head = "macro_rules! event {\n"
    if macros.count(head) != 1:
        raise ValueError(f"the locked version of tracing defines event! in a way that {SILENCE} does not know")
    return macros.replace(head, head + "    ($($event:tt)*) => {{}};\n")


def version_tuple(text):
    """A version as a tuple of three numbers, for comparing."""
    parts = re.match(r"(\d+)(?:\.(\d+))?(?:\.(\d+))?", text.strip())
    if not parts:
        raise ValueError(f"not a version: {text!r}")
    return tuple(int(p or 0) for p in parts.groups())


def satisfies(version, requirement):
    """Whether version meets a Cargo-style requirement made of comparisons such as
    ">=1.2.3, <2"."""
    value = version_tuple(version)
    for part in requirement.split(","):
        match = re.match(r"\s*(>=|<=|>|<|=)?\s*(\S+)\s*$", part)
        if not match:
            raise ValueError(f"cannot read the version requirement {requirement!r}")
        op, bound = match.group(1) or "=", version_tuple(match.group(2))
        if not {">=": value >= bound, "<=": value <= bound, ">": value > bound,
                "<": value < bound, "=": value == bound}[op]:
            return False
    return True
