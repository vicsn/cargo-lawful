"""The roles of the files of a lawful module, by which the audit report sorts what a law reaches.

A file is lawful if it lies in a lawful module (lawful.rs or lawful/), which an auditor reads
rather than Lean proves about, and production otherwise. Lawful files have a role:
  statement   laws.rs and the rest of laws/ (inputs, terms): what the law says
  attacker    laws/attacker.rs: what the adversary controls
  model       environment/model and the shared hash model: what production does not compute
  harness     environment/harness: plumbing that runs production
  extract     environment/extract: searches whose result the law checks
  other       any other file of a lawful module
"""

import os

ROLES = ("statement", "attacker", "model", "harness", "extract", "other")
# The roles that a law assumes rather than runs production through.
ASSUMPTIONS = ("attacker", "model")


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
