"""What the output directory records: digests of the sources, and JSON files."""

import hashlib
import json
import os
import re
import shutil
import tomllib

from .config import CONFIG, IGNORED, REPORT_KEYS
from .term import run

def fingerprint(root, paths, contents=None):
    """A digest of the files paths, with contents, by path, instead of what is on disk."""
    digest = hashlib.sha256()
    for path in sorted(paths):
        data = (contents or {}).get(path)
        digest.update(os.fsencode(path.relative_to(root)) + b"\0")
        digest.update(hashlib.sha256(path.read_bytes() if data is None else data).digest())
    return digest.hexdigest()


# The two lines that cargo lawful coverage --write keeps at the end of a law's doc comment.
GENERATED_DOC = re.compile(rb"^[ \t]*/// (?:(?:Link to production|Public entrypoint):"
                           rb"|Depends \d+% on (?:trusted|formal|lawful) code).*\n?", re.M)


def source_inputs(root, out, artifacts, generated=True):
    """The digest of the sources that an extraction depends on. Without generated, the digest
    leaves out the lines that coverage --write generates in the doc comments of laws."""
    contents = {root / CONFIG: extraction_config(root)}
    paths = sources(root, out, artifacts)
    if not generated:
        for path in paths:
            if path.suffix == ".rs" and b"/// " in (data := path.read_bytes()):
                contents[path] = GENERATED_DOC.sub(b"", data)
    return fingerprint(root, paths, contents)


def restamp(root, out, artifacts, before, apart):
    """After coverage --write: the extraction and the proofs are still those of the source if
    nothing changed but the lines that it generates (apart is the digest without them, taken
    before). Then name the new source in what the output directory records, so that the doc
    comments alone do not ask for a new extraction."""
    after = source_inputs(root, out, artifacts)
    if after == before or source_inputs(root, out, artifacts, generated=False) != apart:
        return
    for name in ("manifest.json", "extraction.json", "report.json"):
        data = load(out / name)
        if data and data.get("inputs", {}).get("source") == before:
            data["inputs"]["source"] = after
            save(out / name, data)


def extraction_config(root):
    """What an extraction depends on in lawful.toml: neither its comments nor its reports."""
    cfg = tomllib.loads((root / CONFIG).read_text())
    return json.dumps({k: v for k, v in cfg.items() if k not in REPORT_KEYS}, sort_keys=True,
                      default=str).encode()


def files(root):
    """The files under a directory, outside Git, Lake and build directories."""
    if not root.exists():
        return []
    return [p for p in root.rglob("*") if p.is_file()
            and not IGNORED.intersection(p.relative_to(root).parts)]


def sources(root, *excluded):
    """The files of the workspace that Git tracks or would, outside the directories excluded (the
    output and the proofs, which are not inputs of the extraction)."""
    names = run(root, "git", "ls-files", "-z", "--cached", "--others",
                "--exclude-standard", capture=True)
    return [root / name for name in names.split("\0") if name
            and not any((root / name).is_relative_to(d) for d in excluded)
            and not (root / name).is_symlink() and (root / name).is_file()]


def save(path, data):
    """Write data as JSON, in one step, so that a reader never sees half of it."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    tmp.replace(path)


def load(path):
    """The JSON of a file, or None if there is none."""
    return json.loads(path.read_text()) if path.exists() else None


def copytree(src, dst):
    """Replace dst with a copy of src, keeping the Lake build of dst."""
    if dst.exists():
        for child in dst.iterdir():
            if child.name != ".lake":
                shutil.rmtree(child) if child.is_dir() else child.unlink()
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns(*IGNORED), dirs_exist_ok=True)
