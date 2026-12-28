"""The binaries of Charon and Aeneas of the release, and the standard library that Charon reads."""

import os
from pathlib import Path
import re
import subprocess

from .config import BUNDLE
from .term import record, session

# The builds of Charon whose standard library is known to hold unoptimized MIR.


def check_sysroot(charon):
    """Fail unless Charon reads the standard library that Miri builds, which keeps the MIR of every
    function as written. Without Miri, Charon falls back on rustc's library and only warns: its
    bodies are optimized, with calls such as Ordering::is_lt inlined, so the extraction is another
    one, which the models of the standard library and the proofs do not fit."""
    if str(charon) in session.sysroots:
        return
    result = subprocess.run([str(charon), "print-sysroot"], capture_output=True, text=True)
    record([str(charon), "print-sysroot"], result.stderr + result.stdout)
    if result.returncode or "falling back to rustc's default sysroot" in result.stderr:
        advice = re.search(r"run `(rustup component add [^`]*)`", result.stderr)
        raise ValueError(
            "Charon found no standard library built by Miri, and rustc's own would change the "
            "extraction: " + (f"run {advice[1]}" if advice else
                              "install the components miri and rust-src of the toolchain that "
                              f"{Path(charon).parent / 'rust-toolchain'} names")
            + f" ({result.stderr.strip().splitlines()[0][:300] if result.stderr.strip() else 'no output'})")
    session.sysroots.add(str(charon))


def tools_paths(cfg):
    """The binaries of Charon and Aeneas: those of the release in the cache, or CHARON and AENEAS. A
    missing one is an error that names the command to install it."""
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    release = cache / "hax/tools/aeneas" / cfg["release"]
    charon = os.environ.get("CHARON", release / "charon")
    aeneas = os.environ.get("AENEAS", release / "aeneas")
    for tool in (charon, aeneas):
        if not Path(tool).is_file():
            raise ValueError(
                f"missing {tool}: install the release {cfg['release']} of Charon and Aeneas with\n"
                f"  sh {BUNDLE / 'install.sh'} {cfg['release']}\n"
                "or set CHARON and AENEAS to the paths of your own builds")
    check_sysroot(charon)
    return charon, aeneas
