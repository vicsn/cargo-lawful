"""cargo lawful init: the first lawful.toml, with the options and assumptions it derives."""

import re

from .config import CONFIG, config, LAWS_MODULE, packages, VERSION
from .term import status
from .store import load
from .models import resolve, with_models
from .derive import derive_assumptions, opaque_functions, without_assumptions, write_assumptions
from .scaffold import scaffold_impls
from .steps import pipeline

SKELETON = f"""\
# cargo lawful (https://github.com/vicsn/cargo-lawful) extracts every implementation of a
# Lawful* trait to Lean with Charon and Aeneas and checks the proof of each of its trait laws. It
# derives the rest (release, features, models, and the Charon options the extraction needs) and
# keeps it in its output directory, derived.json.

version = "{VERSION}"

# Options of Charon that cargo lawful does not derive: --include of the bodies of functions of
# dependencies that the proofs need.
charon = [
]

# Options of Aeneas: -abstract-externals PATTERN for each opaque function that the trait laws may
# assume deterministic and returning on every input. Each is an assumption to review.
aeneas = [
]
"""


def init(root, out, metadata, selected, artifacts, laws_module=LAWS_MODULE, models=None):
    """Write a lawful.toml when there is none; derive its -abstract-externals from an extraction
    without them; then extract with them and list the opaque functions."""
    path = root / CONFIG
    if not path.exists():
        path.write_text(SKELETON)
        status("Created", f"{path}")
    cfg = resolve(root, metadata, with_models(config(root), models))
    scaffold_impls(root, out, cfg, selected)
    bare = without_assumptions(cfg)
    pipeline("track-laws", root, out, bare, selected, metadata, artifacts, laws_module)
    pipeline("extract", root, out, bare, selected, metadata, artifacts)
    manifest = load(out / "manifest.json")["packages"]
    by_name = {p["name"]: p for p in packages(root, metadata, [e["cargo"] for e in manifest.values()])}
    patterns = sorted({p for entry in manifest.values()
                       for p in derive_assumptions(root, out, bare, by_name[entry["cargo"]], entry)})
    before = set(re.findall(r"^\s*\"-abstract-externals\", \"([^\"]+)\"", path.read_text(), re.M))
    write_assumptions(path, cfg, patterns)
    for pattern in patterns:
        status("Assumed" if pattern in before else "New", pattern, "1;33")
    for pattern in sorted(before - set(patterns)):
        status("Dropped", pattern, "1;33")
    cfg = resolve(root, metadata, with_models(config(root), models))
    pipeline("track-laws", root, out, cfg, selected, metadata, artifacts, laws_module)
    pipeline("extract", root, out, cfg, selected, metadata, artifacts)
    for entry in manifest.values():
        opaque = opaque_functions(out, entry)
        listing = out / f"opaque-{entry['package']}.txt"
        listing.write_text("".join(f"{p}\n" for p in opaque))
    status("Initialized", f"{path}: {len(patterns)} assumptions (-abstract-externals) to review")
