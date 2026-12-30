# Changelog

What each version changed. lawful.toml names the version it is written for, so a workspace
that moves to a new one reads the entries between the two.

## 0.41.0

- `cargo-lawful` is rewritten in Rust as a single binary (`cargo install --path .` or
  `cargo build --release`), replacing the Python implementation and the standalone `lint/diff` crate.
- Removed `drops.py` and automatic `Drop` verification (`verified_drops`). `-assume-pure-drop` and
  `-ignore-drop-code` remain rejected; model types with `unsafe` or `Drop` destructors in safe
  Rust via `[models]` or `#[cfg(lawful)]`.

## 0.40.0

- `cargo lawful reduce` tells which options that assume something the extraction does without:
  those that no law reaches, those that change nothing, and those whose removal leaves opaque
  only code of a lower tier. It tries each in an extraction beside the package's, keeps the
  trials, and changes nothing.
- An assumption has a tier, by whose code it is about: target code, a dependency or the
  standard library. The audit report names the tier of each assumption and counts them per
  crate (`tier` and `summary.tiers` in the JSON report), and `probe` says how many of the opaque
  functions are of the workspace.
- `derived.json` keeps why each option was derived (`why`).
- The audit report has one section per crate, what each law reaches, instead of a checklist and
  the laws: an assumption stands with the law that uses it, and what holds for every law (drops,
  statics, options) comes once, first.

## 0.39.0

- `cargo lawful coverage` is gone, with its gate and its doc lines. `cargo lawful audit` reports
  how each law is linked to production, and fails on nothing: neither on a law without a link,
  nor on an entry of `[coverage]` that no longer holds. In a workspace, replace
  `cargo lawful coverage --check` by reading the report of `cargo lawful audit`.
- Laws end with neither `/// Link to production: ...` nor `/// Depends P% on lawful code ...`:
  nothing writes or checks these lines. Remove them, which asks for a new extraction.
- `cargo lawful audit --reverse` (with `--only`) is what `coverage --reverse` was.
- `cargo lawful impact` reads the traces and the links that `cargo lawful audit` leaves under
  `target/lawful/audit`.
- The audit report has no lawful lines: neither the column of its table nor the line counts of
  each law, nor `counts` in the JSON report.
- The scripts of `coverage/` are in `audit/` (`links.py`, `roles.py`, `reverse.py`, `callgraph/`),
  and `#law_coverage` of the Lean checker is gone: `#law_audit` prints what it printed.

## 0.38.0

- `cargo lawful audit --format pdf -o <file>` exports the report as a PDF. It needs Typst on `PATH`.
- The audit report names a trait implementation as `impl Trait for T` and a type as `type T`,
  where it showed the end of a path or listed a type as a function. Each entry of the JSON report
  has a `kind` (fn, type or impl) and a `name`.

## 0.37.0

- The code is the package `cargo_lawful`, which the script `cargo-lawful` starts. Keep the whole
  checkout on `PATH`, as before.
- Each command is a subcommand with its own options: an option that a command does not take is
  an error of the parser, and `cargo lawful <command> --help` lists those it takes. Options
  follow the command.
- The advice for keys that were removed before 0.32.0 (`[proofs]`, `backend`, `anneal`, the paths
  of `coverage.exceptions`) is gone: they are unknown keys. Use `artifacts` for the directory
  of the proofs, and arrays of tables under `[coverage]`.
- The documentation moved from the README to `docs/`.

## 0.36.0 (2026-12-28)

Export per-crate trusted-code audit reports with audit.

## 0.35.0 (2026-12-28)

A model that no law links to production is a model only.

## 0.34.0 (2026-12-28)

Only the features named lawful are enabled by default.

## 0.33.0 (2026-12-28)

Laws in lawful::laws, where claims were in formal::claims.

## 0.32.0 (2026-12-28)

What three agents stumbled on when they proved a pull request.

## 0.31.0 (2026-12-27)

Require the standard library that Miri builds.

## 0.30.0 (2026-12-27)

The Anneal backend moves to the branch anneal.

## 0.29.0 (2026-12-27)

Impact and probe, lint diff --pr, and one part, claim or proof module.

## 0.28.0 (2026-12-27)

Silence-tracing, instead of features of dependencies.

## 0.27.0 (2026-12-27)

Verify which drops have no effect.

## 0.26.0 (2026-12-26)

Features of dependencies, such as tracing/max_level_off.

## 0.25.0 (2026-12-26)

Derive --start-from, and reject it in lawful.toml.

## 0.24.0 (2026-12-26)

Derive --exclude, and reject it in lawful.toml.

## 0.23.0 (2026-12-26)

Lint, and the links of claims to production in lawful.toml.

## 0.22.0 (2026-12-25)

Pin the Lean std models that the BLAKE3 proofs need.

## 0.21.0 (2026-12-24)

Assumed traits, and parts of a package.

## 0.20.0 (2026-12-24)

Pin the Lean std models with Vec::pop and Vec::remove.

## 0.19.0 (2026-12-22)

Say how each claim is linked to production.

## 0.18.0 (2026-12-22)

Check models against the versions a package uses.

## 0.17.0 (2026-12-22)

Report claim coverage and check public entrypoints.

## 0.16.0 (2026-12-21)

Models from several directories, and no two models of a crate.

## 0.15.0 (2026-12-21)

Models from a directory that lawful.toml or --models names.

## 0.14.0 (2026-12-18)

Prove the claims of formal::claims modules.

## 0.13.0 (2026-12-17)

Init scaffolds the implementations of lawful traits.

## 0.12.0 (2026-12-17)

Lawful_auto executes a program symbolically, unfolding on demand.

## 0.11.0 (2026-12-17)

Loops by induction, and preconditions computed by calls.

## 0.10.0 (2026-12-17)

Contracts state in Rust what a function returns.

## 0.9.0 (2026-12-17)

Pin the Aeneas library whose spec of get_unchecked is a theorem.

## 0.8.0 (2026-12-17)

State the hypotheses of the laws as specs.

## 0.7.0 (2026-12-17)

Lawful_auto closes the goals it can without help.

## 0.6.0 (2026-12-17)

Init derives -abstract-externals with --monomorphize.

## 0.5.0 (2026-12-17)

Derive what lawful.toml need not state.

## 0.4.0 (2026-12-17)

Init writes lawful.toml and the Charon options the extraction needs.

## 0.2.0 (2026-12-16)

Check proofs against the Aeneas library with standard library models.
