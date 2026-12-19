#!/bin/sh
# Run one job of the Linux CI: sh tests/ci.sh aeneas|anneal. Installs the job's tools when they
# are missing, then runs its tests. cargo lawful's output for the fixture goes to ci-out/, which
# the workflow uploads.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
mkdir -p ci-out
export PATH="$root:$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
release() { sed -n 's/^release = "\(.*\)"/\1/p' "tests/$1/lawful.toml"; }

case "${1:?usage: ci.sh aeneas|anneal}" in
aeneas)
  # Mathlib and the Lean build need more disk than the runner leaves free.
  sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL
  release=$(release aeneas)
  dir="$HOME/.cache/hax/tools/aeneas/$release"
  if [ ! -x "$dir/aeneas" ]; then
    mkdir -p "$dir"
    gh release download "$release" -R vicsn/aeneas -p aeneas-linux-x86_64.tar.gz -O - | tar xz -C "$dir"
  fi
  toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$dir/rust-toolchain")
  rustup toolchain install "$toolchain" --profile minimal -c rustc-dev,llvm-tools,rust-src
  if ! command -v elan >/dev/null; then
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
      sh -s -- -y --default-toolchain none
  fi
  python3 -m unittest discover -s tests -p "test_[im]*.py" -v
  python3 -m unittest discover -s tests -p test_aeneas.py -v
  python3 -m unittest discover -s tests -p test_library.py -v
  ;;
anneal)
  # Anneal confines Lean elaboration with bubblewrap, which needs unprivileged user namespaces.
  sudo apt-get update -qq
  sudo apt-get install -y -qq bubblewrap
  sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0 || true
  release=$(release anneal)
  if ! cargo anneal --version 2>/dev/null | grep -qF "$release"; then
    cargo install --locked "cargo-anneal@$release"
  fi
  cargo anneal setup --clear-old </dev/null
  status=0
  (cd tests/anneal && cargo lawful check --output-dir "$root/ci-out/anneal" --artifacts proofs) || status=$?
  python3 -m unittest discover -s tests -p test_anneal.py -v
  exit "$status"
  ;;
*)
  echo "unknown job $1" >&2
  exit 2
  ;;
esac
