# Contributing

## The code

`cargo-lawful` is a Rust crate (`src/main.rs` and `src/lib.rs`), one module per concern:

| Module | Holds |
| --- | --- |
| `error` | The error types shared across modules. |
| `config` | The constants, and `lawful.toml`: reading it, checking it and what it leaves out. |
| `term` | Running the tools and reporting: the session, progress bars, the log, failures. |
| `store` | What the output directory records: digests of the sources, and JSON files. |
| `tools` | The binaries of Charon and Aeneas, and the standard library that Charon reads. |
| `rustdoc` | Discovery with rustdoc JSON: lawful implementations, contracts and laws. |
| `patterns` | The name patterns of Charon, and the hints for known failures. |
| `models` | The models of dependencies in safe Rust. |
| `lean` | The Lake project that checks the proofs against the extraction. |
| `extraction` | Charon and Aeneas on a package. |
| `proofs` | Building the proofs, the verdicts, and the goals of a package without proofs. |
| `derive` | The options that repair an extraction, and the assumptions that `init` derives. |
| `scaffold` | The templates of missing lawful implementations. |
| `steps` | The pipeline: `track-laws`, `extract`, `prove`, `check`, `status`. |
| `audit/`, `lint/` | Link analysis, role classification, layout checking, and structural diffing. |
| `initialize`, `auditing`, `reducing`, `changes`, `linters` | The commands `init`, `audit`, `reduce`, `impact` and `probe`, `lint`. |
| `assumptions` | The options that assume something, and the tier of each. |
| `cli` | The command line: one subcommand per command. |

`audit/callgraph` is a separate Rust crate used by `audit --reverse`. The Lean checker is
`lean/LawfulCheck`: `Check.lean` and `Prelude.lean` are trusted, the rest is checked.

Rules that the code keeps:

- No global mutable state: what a run shares is passed explicitly through `term::Session`, and a
  tool that fails returns `Error` with its output.
- Every public item says in a doc comment what it returns or does, in the words of the documentation.
- A function that grows past one screen is split by what its parts are for.
- What cargo lawful derives is written to the output directory only.

## Tests

```sh
cargo test --locked
```

- End-to-end tests run `cargo lawful` on copies of `tests/aeneas`, a workspace with a parent
  library (a lawful trait and a law) and a child library (an implementation, a contract and a law),
  with their proofs. They need the release that `tests/aeneas/lawful.toml` names
  (`sh install.sh <release>`) and elan, and take several minutes.
- `audit/callgraph` has tests of its own: `cargo test` in `audit/callgraph`.

CI runs `cargo build --release --locked` and `cargo test --locked` (`tests/ci.sh`).

## The pins

| What | Where |
| --- | --- |
| The version of cargo lawful | `version` in `Cargo.toml`; a workspace names it in `lawful.toml`. |
| The build of Charon and Aeneas | `release` in the workspace's `lawful.toml`, and in `tests/aeneas/lawful.toml` for the tests. |
| Lean | `lean/lean-toolchain`, which must be that of the Aeneas library below. |
| The Lean library of Aeneas, and Mathlib | `lean/lakefile.toml` and `lean/lake-manifest.json`. It must match the release. |
| The compiler of the call graph (`audit --reverse`) | `audit/callgraph/rust-toolchain`. |

A new release of Charon and Aeneas moves the second, third and fourth together.

## A release

1. A change of behavior gets a new version: `Cargo.toml`, `tests/aeneas/lawful.toml`, the example
   in `docs/configuration.md`, and an entry in `CHANGELOG.md` that says what a workspace must change.
2. Run the tests.
3. Tag the commit `v<version>`: a workspace finds the cargo lawful it names by that tag.

## Removed keys

When a key of `lawful.toml` is removed, add it to `REMOVED` in `src/config.rs` with the version
and what to write instead. An entry stays for `REMOVED_WINDOW` minor versions; a test fails when
one is older, and it is then deleted. `CHANGELOG.md` keeps the advice.
