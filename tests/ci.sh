#!/bin/sh
# Run one job of the Linux CI: sh tests/ci.sh aeneas. Installs the job's tools when they
# are missing, then runs its tests. cargo lawful's output for the fixture goes to ci-out/, which
# the workflow uploads.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
mkdir -p ci-out
export PATH="$root:$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
release() { sed -n 's/^release = "\(.*\)"/\1/p' "tests/$1/lawful.toml"; }

case "${1:?usage: ci.sh aeneas}" in
aeneas)
  # Mathlib and the Lean build need more disk than the runner leaves free.
  sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL
  sh install.sh "$(release aeneas)"
  python3 -m unittest discover -s tests -p "test_audit.py" -v
  python3 -m unittest discover -s tests -p "test_[cdilm]*.py" -v
  python3 -m unittest discover -s tests -p test_aeneas.py -v
  ;;
*)
  echo "unknown job $1" >&2
  exit 2
  ;;
esac
