# Commands

## Commands

* `init` writes a `lawful.toml` when there is none, derives its assumptions, replacing those it
  had ([Assumptions](configuration.md#assumptions)), and extracts with them. It lists the opaque functions of
  dependencies in `opaque-<package>.txt`. First it scaffolds the implementations: a `Lawful*`
  trait's base is its first supertrait that is not lawful (`Block` for `LawfulBlock`), and for
  each type that implements the base of a trait of the selected packages or their
  dependencies but not the trait, it writes an implementation whose required methods are
  `todo!()`, so its trait laws cannot be proved until they are filled in. The template goes into a
  module `lawful` beside the type when the type's crate depends on the trait's crate, and after
  the trait otherwise. A generic implementation keeps the generics and where clause of the
  implementation of the base. Traits without a base are listed for a human to implement.
* `impact` lists the production functions that a change touches, and the laws that reach each
  ([From a change to a law](#from-a-change-to-a-law)).
* `probe` tells whether one function extracts, before there is a law about it.
* `track-laws` records, with private rustdoc JSON, every local, non-blanket implementation of a
  `Lawful*` trait in the selected packages, their laws and their [contracts](proving.md#contracts), in
  `manifest.json`. Packages with neither an implementation nor a law are skipped.
* `extract` tracks the laws again if the source changed since, and translates each such package with Charon, starting from its lawful implementations,
  contracts and modules of laws and swapping in the [models](configuration.md#models-of-dependencies), then
  with Aeneas into `gen/<package>/`, repairing each failure with a
  [derived option](configuration.md#what-cargo-lawful-derives) until Lean builds the extraction. For a package
  without proofs, it writes `Holds.lean` with one goal per trait law and law and `Contracts.lean` with
  one per contract, tried with [`lawful_auto`](proving.md#automation); it adds the goals of new contracts
  to an existing `Contracts.lean`.
* `prove` builds the proofs against the fresh extraction ([What Lean checks](trust.md#what-lean-checks)).
* `audit` exports a [trusted-code audit report](audit.md#audit) for each selected crate from a current extraction,
  with how each law is [linked to production](audit.md#link-to-production).
* `reduce` tells which [assumptions the extraction does without](audit.md#reduce), by a trial
  extraction for each, and what that would leave opaque.
* `lint` runs the [linters](audit.md#linters).
* `status` reports whether the extraction and the proofs are current.
* `check` runs `track-laws`, `extract` and `prove` in order. A package or part that does not extract,
  or whose proofs do not build, leaves the verdicts of the others: the command reports them all, then
  fails.

Without `-p`, the commands take the whole workspace. A workspace need not keep every crate compiling
with `cfg(lawful)`: a package that does not, and whose sources name no `Lawful*` trait, no contract
and no module of laws, is reported as `Skipped` and left out. A package that names one, or that
`-p` selects, must compile.

`-p PACKAGE` selects packages. `--part NAME` selects a [part](configuration.md#configuration) of them, and `--law NAME`
the package or part that holds one law, whose verdict alone is printed. `prove --module NAME` builds
only the module `<Lib>.NAME` of the proofs and what it imports: it is the quick way to iterate on one
file, and checks no law.

Each command but `lint`, `impact` and `probe` requires the directory of the proofs, `--artifacts PATH` or `artifacts` of
`lawful.toml`, and accepts
`--output-dir PATH` for a dedicated empty or previously initialized directory for everything
else. The default is Cargo's target directory plus `lawful/`. The extraction is written there
only: it is derived, so a workspace does not commit it. `--laws-module PATH` (default
`lawful::laws`) names the modules of laws by the end of their path. `--models DIR`
(repeatable) names the directories of the [models of dependencies](configuration.md#models-of-dependencies)
instead of `[[models]]` of `lawful.toml`. Stderr shows a progress
bar for each step on a terminal, then one line per implementation, `Proved <trait> for <type>`,
and one per law, `Proved law <path>`, or `Failed` when the check rejects it. The output of
Cargo, Charon, Aeneas and Lake goes to `lawful.log` in the output directory; a failing step also
prints its last lines or the Lean errors. `-v` shows all of it, and `--json` prints the result
as JSON on stdout.

Every compilation of cargo lawful (rustdoc and Charon) sets `--cfg lawful`, so code needed only for
the proofs, such as the modules of laws, can be compiled with `#[cfg(lawful)]`. Declare it to
the `unexpected_cfgs` lint with `check-cfg = ["cfg(lawful)"]`. It also caps lints at warnings
(`--cap-lints warn`), so that a workspace that denies warnings, such as code only the proofs use,
still extracts.

## From a change to a law

A change to production, such as a pull request, asks two questions: which proved laws does it
touch, and what should now be a law that is not? Two commands answer them from the source, before
any law is written.

```sh
cargo lawful impact main            # the working tree against a revision
cargo lawful impact v1.2..v1.3      # one revision against another
cargo lawful impact                 # against the baseline of [lint.diff]
```

`impact` lists every production function whose code differs. Changes of comments and formatting are
counted and left out, as are lawful modules and tests. It reads the traces of the last
`cargo lawful audit`, and says for each function:

* **Reached by laws**: the laws that run it, and those that rely on it through a
  [refinement](audit.md#link-to-production). The change may have made them false, or made them say too little:
  prove them again, and read their statements against the new code.
* **Reached by no law**: nothing is proved of it. It marks the `async` ones.
* **No longer there**: a law or model that named it is out of date.

If the traces are of another source, it matches functions by name and says so; without traces, or
without a `lawful.toml`, it lists the functions alone. `--json` prints the report as JSON.

```sh
cargo lawful probe storage/src/freezer.rs:120            # the function at a line, as impact prints it
cargo lawful probe -p my-crate 'crate::freezer::_::put'  # or a pattern of Charon
```

`probe` extracts one function with the options of its package (and of `--part NAME`), as if a law
called it, and reports what that takes: `Extracts`, with the options it had to derive and the
functions it calls that stay opaque, or the failure of Charon, Aeneas or Lean with a hint when it is
a known one. It takes seconds to minutes, writes beside the package's extraction (in
`<output>/gen/<package>@probe`), and changes neither the workspace nor `lawful.toml`. An `async`
function is tried like any other, with a note.

For `<file>:<line>` of a method, `probe` asks the compiler where Charon must start, as the file does
not tell: Charon names a method through its type, wherever the `impl` block is, and starts from a
method of a trait implementation through the implementation, `{impl <trait> for <type>}`, which
holds its other methods too. The verdict is that of the function at the line. Each probe derives
its options afresh. For a package without a table `[package.<name>]`, a failure lists the options
that the other packages of `lawful.toml` share, such as the `--opaque` of a type that every
package leaves opaque.

[From a pull request to a law](from-pr-to-law.md) is the loop that uses the two: list what
changed, rank it by risk, probe the candidates, state and prove the laws, and report what is not
proved.
