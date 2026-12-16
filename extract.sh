#!/bin/sh
# Run the pinned Charon and Aeneas on the generated workspace.
set -eu
target=${1:?usage: extract.sh TARGET [OUTPUT_DIR]}
output=${2:-}
cd "$(dirname "$0")/$target"
lib=$(sed -n '/^\[\[lean_lib\]\]/,$ s/^name = "\(.*\)"/\1/p' lean/lakefile.toml)
tools_dir=${XDG_CACHE_HOME:-"$HOME/.cache"}/hax/tools
release=$(cat release)
charon=${CHARON:-"$tools_dir/aeneas/$release/charon"}
aeneas=${AENEAS:-"$tools_dir/aeneas/$release/aeneas"}

llbc_dir="${LAWFUL_CACHE:?}/llbc"
mkdir -p "$llbc_dir"
stage=$(mktemp -d "$llbc_dir/extract.XXXXXX")
trap 'rm -rf "$stage"' EXIT
llbc="$stage/$target.llbc"
set --
while IFS= read -r arg || [ -n "$arg" ]; do
  set -- "$@" "$arg"
done <production.args
target_dir="${LAWFUL_CACHE:?}/charon"
(cd "${LAWFUL_WORKSPACE:?}" && CARGO_TARGET_DIR="$target_dir" "$charon" cargo --preset=aeneas --dest-file "$llbc" "$@")

set --
while IFS= read -r arg || [ -n "$arg" ]; do
  set -- "$@" "$arg"
done <aeneas.args
# Production implements standard library traits whose Lean models have only some of the methods:
# -filter-trait-methods leaves the others out of the extracted implementations.
# Aeneas still writes the files when it fails to translate a body, which it replaces with
# `sorry`: we install them and exit with its status, so that the failure stays visible.
status=0
"$aeneas" -backend lean -split-files -loops-to-rec -extra-includes CommonwareVerification.Prelude \
  -filter-trait-methods "$@" -dest "$stage" -subdir "$lib/Gen" "$llbc" || status=$?

out=${output:-"lean/$lib/Gen"}
mkdir -p "$out"
for name in Types Funs; do
  cp "$stage/$lib/Gen/$name.lean" "$out/$name.lean"
done
# Aeneas declares the items it neither extracts nor models as axioms in templates. We declare
# them as `opaque` constants instead, which Lean does not count as axioms: proofs hold for every
# definition of them, so these files trust nothing.
for name in TypesExternal FunsExternal; do
  template="$stage/$lib/Gen/${name}_Template.lean"
  if [ -f "$template" ]; then
    sed -e 's/^-- This is a template file: .*/-- Written by verification\/extract.sh from the template of Aeneas: each axiom is an opaque constant./' \
      -e 's/^axiom /opaque /' -e 's/^axiom$/opaque/' "$template" >"$out/$name.lean"
  else
    rm -f "$out/$name.lean"
  fi
done
exit "$status"
