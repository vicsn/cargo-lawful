"""Running the tools and reporting: the session, progress bars, the log, and failures."""

import contextlib
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import threading
import time

class Session:
    """What the steps of one run share: where the output of the tools goes, and what was already
    said or found, so that it is said or computed once."""

    def __init__(self):
        # The output of the tools goes to log unless verbose; a failure shows its last lines.
        self.verbose, self.log = False, None
        # Whether a failure is for the caller to diagnose instead of to show.
        self.quiet = False
        # The hints given and the options warned of.
        self.hinted, self.warned = set(), set()
        # The Charon binaries whose standard library is checked, and the verdicts on drops by
        # package and types: a run extracts a package many times.
        self.sysroots, self.drops = set(), {}
        # When a tool that still runs is stopped (time.monotonic), or none: a trial of reduce.
        self.deadline = None


session = Session()


class Failure(ValueError):
    """A tool failed: the message, with the output of the tool for the diagnosis."""

    def __init__(self, message, output=""):
        super().__init__(message)
        self.output = output


@contextlib.contextmanager
def quietly(quiet=True):
    """Run tools whose failures the caller diagnoses and reports itself."""
    before, session.quiet = session.quiet, quiet
    try:
        yield
    finally:
        session.quiet = before


TAIL = 40
TTY = sys.stderr.isatty()
# Counts of done/total that Cargo ("Building [==>  ] 12/345"), Aeneas ("[###--] 43/55") and Lake
# ("[3619/3624]") print as they progress.
COUNT = re.compile(r"\]\s*(\d+)/(\d+)|\[(\d+)/(\d+)\]")
# A line that is only a progress bar of Cargo.
BAR = re.compile(r"^\s*\w[\w -]*:? +\[[=> #-]*\]\s*\d+/\d+")
ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")


def paint(text, color):
    """The text in an ANSI color, on a terminal."""
    return f"\033[{color}m{text}\033[0m" if TTY else text


def status(verb, message, color="1;32"):
    """A line on stderr in the style of Cargo."""
    print(f"{paint(f'{verb:>12}', color)} {message}", file=sys.stderr, flush=True)


class Progress:
    """A Cargo-style bar from 0 to 100% for one step, drawn in place on a terminal."""

    WIDTH = 30

    def __init__(self, verb):
        self.verb, self.fraction, self.drawn = verb, 0.0, -1
        self.draw()

    def update(self, fraction):
        """Move the bar forward to fraction; it never moves back."""
        self.fraction = max(self.fraction, min(fraction, 1.0))
        self.draw()

    def draw(self):
        """Draw the bar, if it shows another percentage than the last time."""
        percent = int(self.fraction * 100)
        if not TTY or session.verbose or percent == self.drawn:
            return
        self.drawn = percent
        filled = int(self.fraction * self.WIDTH)
        bar = "=" * filled + (">" if filled < self.WIDTH else "") + " " * (self.WIDTH - filled - 1)
        sys.stderr.write(f"\r{paint(f'{self.verb:>12}', '1;36')} [{bar}] {percent:3d}%\033[K")
        sys.stderr.flush()

    def clear(self):
        """Erase the bar, before a line is printed."""
        if TTY and not session.verbose:
            sys.stderr.write("\r\033[K")
            sys.stderr.flush()


def record(args, output):
    """Append a command and its output to the log."""
    if session.log is not None:
        with session.log.open("a") as stream:
            stream.write("$ " + " ".join(args) + "\n" + output + "\n")


def show_failure(output):
    # A compiler command line can run to tens of kilobytes: cut each line.
    # Cargo redraws its progress bar in place: keep what each line ends with, and no bar.
    """Print the last lines of the output of a tool that failed, without progress bars and colors,
    and name the log."""
    lines = [piece for line in ANSI.sub("", output).rstrip().splitlines()
             if (piece := line.rsplit("\r", 1)[-1].rstrip()) and not BAR.search(piece)]
    lines = [line if len(line) <= 400 else line[:400] + " ..." for line in lines[-TAIL:]]
    sys.stderr.write("\n".join(lines) + "\n")
    if session.log is not None:
        sys.stderr.write(f"(full output in {session.log})\n")


def quiet_git(args, env):
    """The environment of a tool. Lake compares the remote of each package with its manifest on
    every load, and rewrites the remote when Git's configuration maps the URL to another one
    (url.<base>.insteadOf): each build would then write the packages that every workspace shares.
    Only lake update fetches, under a lock (resolve_dependencies), so the other commands of Lake
    run Git without the user's and the system's configuration."""
    if Path(args[0]).name == "lake" and args[1:2] != ["update"]:
        return {**env, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_SYSTEM": os.devnull}
    return env


def stream(directory, args, env, progress=None, span=(0.0, 1.0)):
    """Run a tool, moving progress through span as it reports counts. Returns its exit status
    and its stdout and stderr together."""
    env = quiet_git(args, env)
    process = subprocess.Popen(args, cwd=directory, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=session.deadline is not None)
    timer = None
    if session.deadline is not None:
        # The tool and what it started: Cargo runs the compiler, which runs Charon.
        timer = threading.Timer(max(0.0, session.deadline - time.monotonic()),
                                lambda: os.killpg(process.pid, signal.SIGKILL))
        timer.start()
    chunks, pending = [], ""
    while True:
        chunk = os.read(process.stdout.fileno(), 65536)
        if not chunk:
            break
        text = chunk.decode(errors="replace")
        chunks.append(text)
        if session.verbose:
            sys.stderr.write(text)
        pieces = re.split(r"[\r\n]", pending + text)
        pending = pieces.pop()
        for piece in pieces:
            match = COUNT.search(piece)
            if match and progress:
                done, total = (int(g) for g in (match.group(1, 2) if match.group(1) else match.group(3, 4)))
                if total:
                    progress.update(span[0] + (span[1] - span[0]) * done / total)
    code = process.wait()
    if timer:
        timer.cancel()
    output = "".join(chunks)
    record(args, output)
    if progress:
        progress.update(span[1])
    return code, output


def execute(directory, args, capture=False, progress=None, span=(0.0, 1.0), **env):
    """Run a tool. Returns its exit status, what it logged (its stdout and stderr together, or with
    capture its stderr, and its stdout if it failed) and with capture its stdout. The log goes to
    the log file, or to stderr with --verbose, and a failure shows its last lines unless the
    session is quiet. Cargo draws its progress for us to read even though its output is a pipe."""
    args = [str(a) for a in args]
    env = {**os.environ, "CARGO_TERM_PROGRESS_WHEN": "always",
           "CARGO_TERM_PROGRESS_WIDTH": "100", **env}
    stdout = None
    if capture:
        result = subprocess.run(args, cwd=directory, text=True, env=quiet_git(args, env),
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        code, stdout = result.returncode, result.stdout
        logged = result.stderr + (result.stdout if result.returncode else "")
        record(args, logged)
        if session.verbose:
            sys.stderr.write(logged)
    else:
        code, logged = stream(directory, args, env, progress, span)
    if code and not session.verbose and not session.quiet:
        if progress:
            progress.clear()
        show_failure(logged)
    return code, logged, stdout


def run(directory, *args, capture=False, progress=None, span=(0.0, 1.0), **env):
    """Run a tool that must succeed: a failure raises Failure with its output. With capture,
    returns its stdout."""
    code, logged, stdout = execute(directory, args, capture, progress, span, **env)
    if code:
        raise Failure(f"{Path(str(args[0])).name} {args[1] if len(args) > 1 else ''} failed "
                      f"with exit status {code}", logged)
    return stdout


def attempt(directory, *args, progress=None, span=(0.0, 1.0), **env):
    """Run a tool that may fail. Returns its exit status and its output."""
    code, logged, _ = execute(directory, args, False, progress, span, **env)
    return code, logged
