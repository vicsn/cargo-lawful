# cargo lawful

A Cargo subcommand that finds every implementation of a `Lawful*` trait in a workspace, extracts
the production crate to Lean with Charon and Aeneas, and checks a proof of every law of every
implementation.

A lawful trait is a Rust trait whose name starts with `Lawful`. Its laws are its provided methods
that return `bool` and that no other provided method calls: each returns `true` on every input
exactly when its property holds of the implementing type. An implementation supplies the required
methods and must not override a law. The trait may live in any crate, such as
`commonware_consensus::formal::LawfulBlock`; the implementations must be in the workspace.

```sh
chmod +x cargo-lawful
export PATH="$PWD:$PATH"
cd /path/to/workspace
cargo lawful check            # the whole workspace
cargo lawful check -p crate   # only the given packages (repeatable)
```

## Commands

* `track-claims` runs rustdoc (private items, JSON) on each selected package and records every
  local, non-blanket implementation of a `Lawful*` trait in `manifest.json`: trait, implementing
  type, span and overridden methods. Packages without one are skipped.
* `extract` runs Charon on each such package, starting from `{impl <trait> for _}` for each of
  its lawful traits, then Aeneas, and writes the Lean definitions to `gen/<package>/`. Items
  that Aeneas neither extracts nor models become `opaque` constants. For a package without proofs
  yet it writes `Holds.lean` with an open goal for each law, from `#lawful_roster`.
* `prove` assembles one Lake project from the bundled checker, the models, and each package's
  proofs with its fresh extraction in `Gen/`, and builds it. The root module of each package runs
  `#check_lawful <crate>`, which fails unless every implementation leaves each law at the trait's
  body and has a theorem `<impl>.<law>.holds` of exactly its statement, using only Lean's
  standard axioms. A `sorry` or an error fails the command.
* `status` reports whether the extraction and the proofs are current.
* `check` runs `track-claims`, `extract` and `prove` in order and stops on the first
  failure.

Each command accepts `--output-dir PATH` for a dedicated empty or previously initialized
directory. The default is Cargo's target directory plus `lawful/`. Stderr shows a progress bar for each
step on a terminal, then one line per implementation: `Proved LawfulBlock for <type>`, or
`Failed` when `#check_lawful` rejects it. The output of Cargo, Charon, Aeneas and Lake goes to
`lawful.log` in the output directory; a failing step also prints its last lines or the Lean
errors. `-v` shows all of it, and `--json` prints the result as JSON on stdout. When a package's proofs live in the repository, `extract` reports
whether a committed `Gen/` beside them matches the fresh extraction.

## Configuration

`lawful.toml` at the workspace root:

```toml
# The vicsn/aeneas build whose Charon and Aeneas extract the crates.
release = "build-20db1d0"
# Options of Charon, with full crate names (no crate::).
charon = [
  "--include=alloy_rlp::*",
  "--opaque=tempo_primitives::*",
]
# Options of Aeneas. Paths are relative to the workspace root.
aeneas = [
  "-abstract-externals", "alloy_rlp::encode::encode",
]

# Optional: features that compile the implementations, in each package that has them.
features = ["formal"]
# Optional: a Lake package of Lean models of third-party items (trusted).
models = "verification/models"

# Optional: Lean proof directories in the repository. Default: <output>/proofs/<package>.
[proofs]
tempo-consensus = "verification/block-encoding/lean/TempoBlockEncoding"
```

The name of a proof directory is the name of its Lean library (by default the crate name in
CamelCase). Its modules import the extraction as `<Lib>.Gen.Funs`.

## Requirements

Python 3.11+ on Unix, Git, the workspace's Rust toolchain, and elan with the Lean version in
`lean/lean-toolchain`. Discovery uses private rustdoc JSON with `RUSTC_BOOTSTRAP` scoped to the
documented crate. Lake fetches the pinned Aeneas library. Charon and Aeneas come from
`~/.cache/hax/tools/aeneas/<release>/`, or set `CHARON` and `AENEAS` to their paths.

## Trusted base

The compiler, Charon, Aeneas, Lean, the checker in `lean/CommonwareVerification/Check.lean` and
`Prelude.lean`, the models, and the functions listed in `-abstract-externals`, which are assumed to
return. The checker comes from the `verification/lean` library of the Commonware monorepo.

## License

This project is dual licensed under the [MIT](LICENSE-MIT) and [Apache 2.0](LICENSE-APACHE)
licenses.
