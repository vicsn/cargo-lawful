#!/bin/sh
# Install what cargo lawful runs besides Python, Git and Cargo:
#
#   sh install.sh <release>      # the release that lawful.toml names, such as build-adc5eea
#
# - Charon and Aeneas of that release of https://github.com/vicsn/aeneas, into
#   ~/.cache/hax/tools/aeneas/<release>/ (or under XDG_CACHE_HOME);
# - the Rust toolchain that the release names, with the components Charon needs, miri among them;
# - elan, which fetches the Lean version of lean/lean-toolchain on the first build.
#
# It skips what is there. Lake fetches the Lean library of Aeneas and Mathlib on the first
# cargo lawful check. Releases hold builds for Linux only: elsewhere build Charon and Aeneas from
# the fork and set CHARON and AENEAS to their paths.
set -eu
release=${1:?usage: sh install.sh <release>, the one that lawful.toml names}
dir="${XDG_CACHE_HOME:-$HOME/.cache}/hax/tools/aeneas/$release"
if [ ! -x "$dir/aeneas" ] || [ ! -x "$dir/charon" ]; then
  case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) asset=aeneas-linux-x86_64.tar.gz ;;
  Linux-aarch64 | Linux-arm64) asset=aeneas-linux-aarch64.tar.gz ;;
  *)
    echo "install.sh: the release $release has no build for $(uname -s) $(uname -m): build" \
      "Charon and Aeneas from https://github.com/vicsn/aeneas and set CHARON and AENEAS" >&2
    exit 1
    ;;
  esac
  mkdir -p "$dir"
  curl -sSfL "https://github.com/vicsn/aeneas/releases/download/$release/$asset" | tar xz -C "$dir"
fi
toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$dir/rust-toolchain")
rustup toolchain install "$toolchain" --no-self-update --profile minimal -c rustc-dev,llvm-tools,rust-src,miri
if ! command -v elan >/dev/null && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
    sh -s -- -y --default-toolchain none
  echo "install.sh: add $HOME/.elan/bin to PATH" >&2
fi
echo "install.sh: Charon and Aeneas $release are in $dir"
