# cargo lawful

A Cargo subcommand that finds every implementation of a `Lawful*` trait and every law in a
workspace, extracts the production crate to Lean with Charon and Aeneas, and checks a proof of
every trait law of every implementation and of every law.

A lawful trait is a Rust trait whose name starts with `Lawful`. Its trait laws are its provided methods
that return `bool` and that no other provided method calls: each returns `true` on every input
exactly when its property holds of the implementing type. An implementation supplies the required
methods and must not override a trait law. The trait may live in any crate, including a dependency;
the implementations must be in the workspace.

A law is a function of a workspace package that returns `bool`, directly in a module whose path
ends with `lawful::laws` (`--laws-module` names another): it returns `true` on every input
exactly when its property holds. Every function of such a module is a law, so the module holds
nothing else; what the laws are stated in goes in its submodules.

```sh
chmod +x cargo-lawful
export PATH="$PWD:$PATH"
cd /path/to/workspace
cargo lawful check --artifacts ../proofs            # the whole workspace
cargo lawful check -p crate --artifacts ../proofs   # only the given packages (repeatable)
```

The directory of the proofs is required: `--artifacts`, or else `artifacts` in `lawful.toml`
([Configuration](#configuration)). The workspace need not contain it. The proofs of a package
are the Lean library `<artifacts>/<Lib>`, where `<Lib>` is the crate name in CamelCase, and its
modules import the extraction as `<Lib>.Gen.Funs` and `<Lib>.Gen.Types`. `extract` writes a
library there for a package that has none.

## What is trusted

![The flow of cargo lawful for a dependency that states trait laws and a client that implements them, colored by who audits each input](docs/audit.svg)

Only the colored inputs are trusted:

* **Once, for everyone:** the compiler, Charon, Aeneas, Lean, the statements of the checker
  (`lean/LawfulCheck/Check.lean` and `Prelude.lean`), and the models: Aeneas's library for the
  standard library, and [models of dependencies](#models-of-dependencies). Each is pinned, so a
  new pin or a new model needs a new audit.
* **By the library:** its trait laws, and the assumptions of its own implementations. Its clients reuse
  them.
* **By the client:** its implementations (what they override is part of the trait laws' statement) and
  their assumptions.

An *assumption* is what an option of `lawful.toml` takes for granted without a proof. [Options](#options)
marks every option that makes one, mostly `-abstract-externals`. Aeneas already models every function as a
function of its arguments.

Everything else needs no review. An item that is neither extracted nor modeled becomes an
`opaque` constant, of which Lean knows only the type: a trait law that needs more of it fails rather than
holds by accident. The extraction, the [contracts](#contracts) and the proofs are checked by Lean
([What Lean checks](#what-lean-checks)), so a wrong one fails. An AI can therefore write the proofs and
choose the options that assume nothing.

## What Lean checks

`prove` builds the proofs with the bundled checker. For each package, `#check_lawful <crate>`
fails unless every implementation leaves each trait law at the trait's body and has a theorem
`<impl>.<trait_law>.holds` whose statement is exactly `lawful% <impl> <trait_law>`, using only Lean's
standard axioms:

> For all parameters of the implementation and all arguments of the trait law, if each function of
> every trait implementation among them returns (`∀ x, f x ⦃ _ => True ⦄`), the trait law returns
> `ok true`.

The hypotheses take the abstracted functions of the assumptions too, which Aeneas passes as the
fields of a structure `Externals`. They are stated as specs, so Aeneas's `step*` steps over the
calls. `#check_laws <module>` fails unless every constant directly in the namespace of a module
of laws is a law with a theorem `<law>.holds` stating exactly `law% <law>`:

> For all arguments of the law, if each function of every trait implementation among them
> returns, the law returns `ok true`.

So a law holds for every implementation of its traits whose functions return, and a loop in the
law itself (which Aeneas extracts to a function `<law>_loop` beside it) fails the check: move
it into a function of another module. `#check_contracts <crate>` checks a theorem
`<contract>.holds` of `law% <contract>` for every contract the same way. A `sorry` or an error
fails the command. `Check.lean` states all this precisely.

## Commands

* `init` writes a `lawful.toml` when there is none, derives its assumptions, replacing those it
  had ([Assumptions](#assumptions)), and extracts with them. It lists the opaque functions of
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
  `Lawful*` trait in the selected packages, their laws and their [contracts](#contracts), in
  `manifest.json`. Packages with neither an implementation nor a law are skipped.
* `extract` tracks the laws again if the source changed since, and translates each such package with Charon, starting from its lawful implementations,
  contracts and modules of laws and swapping in the [models](#models-of-dependencies), then
  with Aeneas into `gen/<package>/`, repairing each failure with a
  [derived option](#what-cargo-lawful-derives) until Lean builds the extraction. For a package
  without proofs, it writes `Holds.lean` with one goal per trait law and law and `Contracts.lean` with
  one per contract, tried with [`lawful_auto`](#automation); it adds the goals of new contracts
  to an existing `Contracts.lean`.
* `prove` builds the proofs against the fresh extraction ([What Lean checks](#what-lean-checks)).
* `coverage` reports [law coverage](#law-coverage) from a current extraction.
* `audit` exports a [trusted-code audit report](#audit) for each selected crate from a current extraction.
* `lint` runs the [linters](#linters).
* `status` reports whether the extraction and the proofs are current.
* `check` runs `track-laws`, `extract` and `prove` in order. A package or part that does not extract,
  or whose proofs do not build, leaves the verdicts of the others: the command reports them all, then
  fails.

Without `-p`, the commands take the whole workspace. A workspace need not keep every crate compiling
with `cfg(lawful)`: a package that does not, and whose sources name no `Lawful*` trait, no contract
and no module of laws, is reported as `Skipped` and left out. A package that names one, or that
`-p` selects, must compile.

`-p PACKAGE` selects packages. `--part NAME` selects a [part](#configuration) of them, and `--law NAME`
the package or part that holds one law, whose verdict alone is printed. `prove --module NAME` builds
only the module `<Lib>.NAME` of the proofs and what it imports: it is the quick way to iterate on one
file, and checks no law.

Each command but `lint`, `impact` and `probe` requires the directory of the proofs, `--artifacts PATH` or `artifacts` of
`lawful.toml`, and accepts
`--output-dir PATH` for a dedicated empty or previously initialized directory for everything
else. The default is Cargo's target directory plus `lawful/`. The extraction is written there
only: it is derived, so a workspace does not commit it. `--laws-module PATH` (default
`lawful::laws`) names the modules of laws by the end of their path. `--models DIR`
(repeatable) names the directories of the [models of dependencies](#models-of-dependencies)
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
`cargo lawful coverage`, and says for each function:

* **Reached by laws**: the laws that run it, and those that rely on it through a
  [refinement](#law-coverage). The change may have made them false, or made them say too little:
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

So the loop for a change is:

1. `impact`: list what changed. For each function, write down what could go wrong if it were wrong.
2. Rank by that risk, not by which is easiest. `probe` the candidates: one that does not extract
   needs a law on a function it calls, or a model with a law or a test that links it to
   production, and the report says which.
3. State each law on production's function, and run it as a test on the code before the change: a
   law that also holds there says nothing about the change.
4. `check --law NAME` until it is proved, then `coverage --check` and `lint`.

[The style](docs/style.md) says how a lawful module is laid out and how laws, their doc comments and
their proofs are written. [From a pull request to a law](docs/from-pr-to-law.md) is this loop as a one-page guide: the kinds of
law and when each fits, what to do with a function that does not extract, and how to tell that a
law says something.

## Law coverage

After `check` or `track-laws` and `extract`, run `cargo lawful coverage`. It traces each
tracked law through the extracted functions and counts distinct source lines per law.
The report separates the statement, model and harness under `lawful/` from production code.
It measures which functions a law reaches. It does not establish that the law was proved.
Use `-p PACKAGE` to select a package. Reports and traces live under `target/lawful/coverage`.

* `--write` updates generated Rust doc comments. The two lines that it generates are no input of
  the extraction: after it, `status` and `coverage --check` still find the extraction and the proofs
  current. Any other change of the source asks for a new extraction.
* `--check` rejects stale comments.
* `--public` requires each law to reach a public API through its statement or harness.
  A `[coverage]` table enables this by default. Rustdoc supplies the public API.
* `--reverse` uses cargo-dylint and the toolchain in `coverage/callgraph/rust-toolchain`
  to report which public functions can reach covered code. Trait dispatch is an upper
  bound. Use `--only src/path/` to restrict the report to a source prefix.

All keys below are optional.

```toml
[coverage]
packages = ["other-library"] # more workspace libraries to document, beside those the laws reach

[[coverage.refinements]]     # a law that proves a model to match a public function
module = "my_crate::lawful::laws"
law = "check_matches_rules"
model = "my_crate::lawful::environment::rules::check"
function = "Scheme::check"

[[coverage.models]]          # the other functions of a model
module = "my_crate::lawful::laws"
unlinked = [                 # no law proves them to match a public function
  "my_crate::lawful::environment::rules::decode",
]
helpers = []                 # they are a part of a model

[[coverage.exceptions]]      # laws that neither call a public function nor run a proved model
module = "my_crate::lawful::laws"
laws = ["decode_ignores_order"]
reason = "why"
```

`module` is the full path of a module of laws, and `model` that of a function. `function` is a public
function as the report displays it, such as `<Type as Trait>::method`. A refinement must reach
both functions. Other laws in that module reaching the model function then receive credit for the
public function through that refinement. Coverage fails if lawful code calls a function of a model's
file that neither the refinements nor the models list.

`--write` ends the doc comment of each law with two lines:

```rust
/// Link to production: `Scheme::check` proved (`check_matches_rules`); `decode` MODEL ONLY.
/// Depends 100% on lawful code (statement 4%, assumptions 22%, plumbing 74%) of 681 lines.
```

The first says how the law reaches each public function: it `calls` it, or it runs a model that a
refinement law `proved` to match it, or that is `MODEL ONLY`: no law links it to production,
whether a test compares the two or not. The second
says how much of what the law runs is lawful code, which an auditor reads. A law about a model
depends on lawful code alone, whether the model is linked to production or not.

## Audit

After `check` or `track-laws` and `extract`, run `cargo lawful audit` to export a report of the
trusted code and assumptions each law (and each `Lawful*` trait implementation) depends on:

```sh
cargo lawful audit -p my-crate                   # Markdown report on stdout
cargo lawful audit -p my-crate -o audit.md       # write Markdown to a file
cargo lawful audit -p my-crate --format json     # machine-readable JSON (or --json)
cargo lawful audit --law my_law                  # report one law
```

The report requires a current extraction, notes whether the proofs are current, and lists:

* **Shared trusted base:** workspace revision, `cargo-lawful` version, Charon/Aeneas `release`,
  pinned third-party Rust `[[models]]` (and `lean-models`), and the `[lint.diff]` baseline.
* **Per-law and crate-level trusted code:**
  * `lawful/` files and functions reached, grouped by role (`statement`, `attacker`, `model`,
    `harness`, `extract`, `other`), plus any `Assumed*` trait laws in the law's signature and the
    law's `Link to production`.
  * Third-party Rust crate models (`[[models]]`) reached by the law, by crate, file and function.
  * Exact Aeneas `-abstract-externals` fields actually referenced by each law, matched back to
    `lawful.toml` and its `# Assumption` comments.
  * Reachable `--opaque` types (assumed to have pure, non-panicking drops), tagged as explicit
    (`lawful.toml`), auto-derived (`derived.json`), or external.
  * Types whose `Drop` implementation `drops.py` verified (`-assume-pure-drop`), and any
    `LazyLock` / `OnceLock` statics in the extraction.
  * Package/part-level tooling assumptions from `lawful.toml` (`silence-tracing = true`,
    `--inline`, `--inline-mut`, stdlib `--include`, and any unclassified options).

### Limitations

* **Production `cfg(lawful)` and `silence-tracing` call sites:** `audit` reports
  `silence-tracing = true` at the package level, and does not scan production files for
  `#[cfg(lawful)]` / `#[cfg(not(lawful))]` branches or individual `tracing::` macro call sites.
* **Package granularity:** `audit` reports whole packages (covering all parts of a package) or a
  single `--law`; `--part` is not supported.
* **Lean standard library:** Aeneas's `Aeneas.Std` Lean models are treated as part of the shared
  pinned trusted base rather than enumerated per law.
* **Inlined and stdlib-specialized functions:** Charon `--inline`, `--inline-mut` and stdlib
  `--include` options erase or replace call sites before Lean sees them, so they are reported at
  the package/part level rather than narrowed per law via a pre-inlining MIR call graph.

## Linters

`cargo lawful lint` checks the source, without an extraction or proofs. Name linters to run only those:

* `lint layout` checks that every lawful module has the same file layout, that its `cfg` gates name
  `lawful`, and that `lawful.toml` states what each package's `-abstract-externals` assume. The rules are at
  the top of [`lint/layout.py`](lint/layout.py). It needs no configuration.
* `lint diff` checks that production code is that of a baseline commit, so that the lawful work does not
  change what ships. It ignores comments, formatting, and items that only `cfg(lawful)`, `cfg(test)`
  or an ignored feature compiles. `--report` prints every difference and succeeds. It runs when
  `lawful.toml` has a table `[lint.diff]`, and its clone needs the history of the baseline.

```toml
[lint.diff]
baseline = "52a9243bc1f191db934fe9402240ce9a037a97fa"
ignored-features = ["fuzzing"]     # optional: features that no shipping build sets
exempt-crates = ["my-crate"]       # optional: directories of crates that may still differ
exempt-files = ["other/src/a.rs"]  # optional
```

`lint diff --pr REV` (or `--pr A..B`) is for a branch that holds a pull request beside the lawful
modules: production must then be the baseline's after the changes of the commit `REV`, so that the
request's own changes are no violation and any other is. It fails if those changes do not apply to
the baseline; merge upstream and move the baseline then.

An exemption of a crate or file that matches the baseline is an error, so that the lists only shrink.
Neither `[lint]`, `[coverage]` nor a comment of `lawful.toml` is an input of the extraction: changing them
does not require another.

## Configuration

What cargo lawful can derive and what needs no review lives in its output directory
(`target/lawful/`): `derived.json` and the extraction. The proofs, which need no review either
but are costly to write again, live in the directory of the proofs. `lawful.toml` at the
workspace root holds the rest: the [options](#options) that depend on the proofs, and those that need an
audit.

```toml
version = "0.36.0"              # the version of cargo lawful (cargo lawful --version)
artifacts = "verification"      # optional: the directory of the proofs, unless --artifacts names one
charon = [                      # options of Charon (full crate names)
  "--include=my_codec::decode",
]
aeneas = [                      # options of Aeneas; init derives these assumptions
  "-abstract-externals", "my_codec::hash",
]

# Optional, instead of what cargo lawful derives:
release = "build-20db1d0"       # the vicsn/aeneas build of Charon and Aeneas
features = ["lawful"]           # the features that compile the implementations
lean-models = "lean/models"     # a Lake package of Lean models (trusted)
[[models]]                      # models in safe Rust (trusted), unless --models names directories
path = "../my-models"           # a directory, relative to the workspace root
crates = ["bytes"]              # optional: default, every model that covers the locked versions
[[models]]                      # another directory, which must model other crates
git = "https://github.com/vicsn/aeneas-models"
rev = "55c9d999732a28f479573c937f88b3dacb965f74"
[package.my-crate]              # for one package: options added to those above, and its features
charon = ["--include=my_dep::parse"]
aeneas = ["-abstract-externals", "my_dep::digest"]
features = ["fuzzing"]
silence-tracing = true          # leave out its log events: an assumption, see below
[package.my-crate.part.tables]  # laws extracted and proved apart, in the library MyCrateTables
laws = ["tables::lawful::laws"]
charon = ["--inline=my_crate::Index::new"]
```

A table `[package.<name>.part.<part>]` takes modules of laws out of the package's extraction, for
instance because they need an option that would change what the other proofs read. It uses the
`charon` and `aeneas` of the workspace and its own, not those of the package's table.

`silence-tracing = true` extracts a package without the events of the crate `tracing` (`debug!`, `event!` and so
on, not spans), which Aeneas can not translate. ⚠️ It assumes that logging, and computing what is logged,
changes nothing else. The workspace does not change: Charon runs in a view of it, `<output>/workspace`, whose
`[patch]` replaces the locked version of `tracing` by a copy, `<output>/tracing`, with one more line, by which
`event!` expands to nothing.

A table `[package.<name>]` keeps the includes and the assumptions of one package apart from
those of the others: each extraction uses only its own (`init` writes the assumptions it derives
to the workspace's `aeneas`).

### Options

Start without options: `extract` [derives](#what-cargo-lawful-derives) many of them. Add one when a proof or
the extraction needs it, to the table of the package that needs it, and prefer those that assume nothing.
Each ⚠️ is an assumption: say in a comment why it holds.

| Option | Use it when | Assumes |
| --- | --- | --- |
| `--include=<item>` | a proof is stuck on an opaque item, whose definition it needs | nothing |
| `--opaque=<item>` | no proof reads the item, or it does not extract | nothing for a function; ⚠️ for a type, that dropping it returns and has no effect, also where cargo lawful derives the option |
| `--hide-traits=<trait>` | a trait does not extract, and nothing calls its methods | nothing |
| `--dissolve-traits=<trait>` | traits refer to each other, and are only used on known types | nothing |
| `--remove-unused-clauses-of=<item>` | a bound that the item does not use gets in the way | nothing |
| `--duplicate-defaulted-methods` | an implementation needs its own copy of the provided methods | nothing |
| `--monomorphize-mut=except-types` | generic items are used with types that hold a `&mut` | nothing |
| `--inline-mut-closures` | a closure that captures a `&mut`, or another value that holds one, is passed to a generic function | nothing |
| `--keep-called-closures` | with the former, the function that defines a closure also calls it | nothing |
| `--inline-mut=<function>` | with `--inline-mut-closures`, a body is needed to inline it, and should stay opaque elsewhere | nothing |
| `--inline=<function>` | a function does not extract by itself, but does in its callers | nothing for a function; ⚠️ for a provided method of a trait, that the implementations which override it do the same |
| `-abstract-externals <function>` (Aeneas) | a trait law needs an opaque function to return, and its body is too deep to include | ⚠️ it returns on every input, and its result depends only on its arguments |

* **Unmatched.** `extract` reports an `--include` whose pattern names no
  item of the translation, with the items of the same last name: Charon accepts such an option and
  does nothing. The usual cause is a method named by its trait, where the body is in an
  implementation (`rate::_::supports`, not `rate::Rate::supports`).
* **Patterns.** An item is a path. `_` matches any element of it, and `{impl <trait> for <type>}` an implementation;
  `-abstract-externals` only takes `_` for these, and implies `--opaque`. A pattern covers what the item
  contains, and the most precise one wins: `--opaque=a::b` with `--include=a::b::f` extracts only `f` of `a::b`.
* **⚠️ Specialization.** The compiler replaces some generic code of the standard library by a specialized version,
  as in `Iterator::zip`. The three options that bring in a body, `--include`, `--inline` and `--inline-mut`, take
  the generic one, and assume that both do the same.
* **⚠️ Without an option,** a static `LazyLock` is translated as its value: its initializer must be deterministic
  and have no other effect.
* **Rejected.** cargo lawful derives `--exclude` and `--start-from`, and [verifies](#drops) what `-assume-pure-drop` and
  `-ignore-drop-code` would assume, so `lawful.toml` can not set them.
* **Others.** Every other option of Charon and Aeneas is passed on as it is. Take it for an assumption until you
  have audited it.

[Models](#models-of-dependencies), `lean-models` and `silence-tracing` ([above](#configuration)) are trusted
too. [Assumptions](#assumptions) tells how to choose between an include and an assumption, and how to audit one.

### What cargo lawful derives

* `release`: the build this version of cargo lawful pins (`build-rust-models.local`).
* `features`: the features named `lawful` of the workspace's packages, unless the
  package's table names its own.
* `crates` of each `[[models]]`: the models of the [model directory](#models-of-dependencies)
  that cover every version of their crate the package uses. cargo lawful pins no models:
  without `[[models]]` or `--models`, it uses none.
* Where the extraction starts (`--start-from`): the lawful implementations, contracts and modules of
  laws of the package, and the trait laws of each trait named `Assumed*` that its laws are generic over,
  which no law calls. The trait may be of any package of the workspace.
* The module of each lawful or assumed trait of another crate (`--include`), whose provided methods are the
  trait laws, and `--opaque` for each function of `-abstract-externals`.
* The Charon options that make the extraction go through. `extract` repairs each failure of
  Charon, Aeneas, or Lean on the extraction with one option and extracts again, until Lean
  builds the extraction:

| Failure | Option |
| --- | --- |
| Anything in a dependency, the first time | `--opaque=<crate>::*`: the trait laws use most dependencies only through signatures |
| A trait declaration Lean rejects, or a trait whose clauses Charon cannot find | `--hide-traits=<trait>` |
| Code that reads the fields of an opaque type | `--include=<type>` |
| An instance defined by a provided method that is opaque (`impl_def: could not resolve recursive fields`) | `--include=<trait>::<method>` |
| An implementation in the crate under proof, of a trait that is not lawful | `--hide-traits=<trait>` |
| A closure or an implementation of a standard library trait in the crate under proof, or a use of a standard library item Aeneas does not translate | `--opaque=<item>` |
| A trait, or an implementation or a method of it, some methods of which nothing calls | `--exclude=<trait>::<method>` for each of those |
| Anything else in a dependency | `--opaque=<item>` |

`--exclude` comes first, before a trait that fails is hidden. cargo lawful follows the calls from where
the extraction starts, and leaves out the methods of the trait that none of them reaches, or of a trait
of the standard library only those that Aeneas names. Charon reports an error if a method that is left
out is called after all.

For a failure it knows but cannot repair, it prints a hint: for instance to try `--mir=elaborated`
when Aeneas rejects a loop with "Breaks to outer loops".

It blames the item where a failure arises, not the items that fail because they use it, never
leaves opaque a function of the crate under proof or an item where extraction starts, and stops
with the failures it cannot repair. [Options](#options) tells what each option does. The derived
options are kept in `<output>/derived.json` for the next extraction; changing the Charon
options, release, features or models of `lawful.toml`, `Cargo.lock` or the version of cargo
lawful derives them again.

### Drops

Aeneas translates the drop of a value as nothing, which is right only if the destructor that runs has no
effect that the proofs could miss. For each type of the extraction that implements `Drop`, cargo lawful
translates the implementation again, with the bodies of everything that it calls and the
[models](#models-of-dependencies), and verifies (`drops.py`) that it returns on every value and only
writes the memory of the dropped value. `extract` reports the drops that it verified. Aeneas translates
the calls of the others, or rejects them. A drop is not verified if it writes through a borrow, may
panic, computes numbers that may overflow, or has a loop which does not take an element from the same
slice iterator each time. Nor is it if it calls a method of a trait on a value of a generic parameter, as
that of `Zeroizing<Z>` does. If it drops values of a generic parameter, the drop of every type that stands
for the parameter must have no effect either, also where only the calls of generic functions tell this
type.

The model of `zeroize` in [aeneas-models](https://github.com/vicsn/aeneas-models) lets this work for
the destructors that wipe secrets with this crate, whose own code uses volatile writes and assembly.

The verification assumes that the `unsafe` code it interprets has no undefined behavior, and trusts its
description of a few functions of the standard library (`PRIMITIVES` in `drops.py`).

### Assumptions

A trait law that calls an opaque function on some input returns `true` only if that function returns,
so the assumptions a trait law needs are the opaque functions it reaches. `init` derives them: Charon
translates the crate with `--monomorphize` from the lawful implementations (the Charon of vicsn's
`rust-models` branch starts from the methods of a trait implementation in this mode), so that
each call resolves to the function it runs and only what the trait laws reach is translated, from an
extraction without the old list. The opaque functions of that translation are the list, less
those of the standard library and of the modeled crates. The standard library also calls back
into the crate (`PartialEq::ne` calls `eq`), which a translation that leaves its bodies opaque
misses, so `init` translates a second time with them and adds the opaque functions that code
outside the standard library calls there. A function the derivation misses stays opaque, so the
proof that needs it fails. The list may keep a function that is called only where no input
reaches.

To audit an entry, find the function (`Externals` in `<output>/gen/<package>/Types.lean` lists
them with their types), and check that it and what it calls read no hidden state (globals,
`Cell`, randomness, time, I/O) and cannot panic on any input, including overflow, indexing and
`unwrap`.

Every opaque function on the path of a trait law needs an include or an assumption, and the two pull
against each other. An include brings in the body with everything it calls, often more opaque
functions that need the same choice: the `PartialEq` of Tempo's `BlockBody` compares every
transaction, so including it would mean extracting keccak and every transaction encoding, and it
is assumed instead. An assumption makes the proof shallow but the trait law weaker, and it only says
that a function returns: a trait law that depends on what a function computes, such as Tempo's trait laws
on alloy-rlp's header decoding, needs the include, perhaps with a [contract](#contracts) on it.
So include what a trait law depends on and what is small to prove, such as an error conversion whose
body is `ok source`; assume what is deep and only has to return.

### Automation

`LawfulCheck.Auto` (checked, not trusted) has the tactic `lawful_auto`, which tries to close a
goal about the extraction without help:

1. A goal `∃ v, f = ok v`, `∃ v, f = ok v ∧ P v` or `f = ok v` becomes a spec, which `step*`
   uses, and it unfolds the function the goal is about.
2. It executes the program symbolically: `step*` steps with the `@[step]` specs and the
   hypotheses in spec form, and where it stops, the first call of the program decides the next
   move: split an `if` or a `match` (by lemmas, not `simp`, which large programs defeat), take
   apart a pair, prove a loop by induction (see [Loops](#loops)), or unfold an extracted function,
   a trait implementation or a model of a Rust function, on demand.
3. It closes each goal left with `scalar_tac` (after evaluating constants), `simp_all`,
   `agrind`, `grind`, `aesop` or a case split on the Boolean atoms, or fails with the goal where
   it stopped: start the proof by hand from there.

The check accepts Lean's three standard axioms only. `native_decide` and `bv_decide` add one of
their own: a module that uses them builds, and the check of a trait law or a law whose proof depends on
it fails at the end. `prove` warns of each use before it builds.

`extract` tries it on every trait law and contract of a package without proofs, and keeps what it
closes. On the block encoding of Tempo, without hints, it closed 22 of the 75 lemmas of a
hand-written proof and 77 of its 101 `have` steps; aesop alone closed 11 lemmas, and Duper and
lean-auto none that it did not. It also proves four contracts there, among them the bounds of
`alloy_rlp`'s `Header::decode`. Use it on each lemma and `have` before writing a proof by hand.

### Contracts

A contract states in Rust what a function the trait laws call returns, so that the proofs of the trait laws
can rest on it. It is a function of a workspace package whose name starts with `contract_` and
that returns `bool`: `true` on every input exactly when its property holds. Its body calls the
function first, after an optional precondition (`if !p { return true; }`):

```rust
/// Once a rule requires the canonical encoding, it requires it of every later block.
fn contract_canonical_stays_required(rule: EncodingRule, timestamp: u64, later: u64) -> bool {
    if later < timestamp {
        return true;
    }
    let required = rule.is_canonical_required(timestamp);
    !required || rule.is_canonical_required(later)
}
```

A contract is a proof obligation, not an assumption ([What Lean checks](#what-lean-checks)).
`extract` writes `Contracts.lean` with the theorem of every contract (or adds those it lacks),
tries `lawful_auto` on
them again and again while it closes more, and after each writes
`@[step] theorem <contract>.spec : contract_spec% <contract>`: the contract as a step spec of the
function it calls first, `f xs ⦃ r => k r = ok true ⦄` with the precondition as a hypothesis,
which `step*` uses in the proofs of the other contracts and of the trait laws.

A precondition may be computed by a call, as in `if !is_valid(x) { return true; }`: the spec
then assumes `is_valid x ⦃ v => v = true ⦄` and is of the first call after it. A contract that
needs a value computed by another call takes it as a parameter, with a precondition that
relates the two.

### Loops

Aeneas extracts a loop as a function of its own that calls itself. Where a program calls such a
function, `lawful_auto` proves it by induction over the iterations (`lawful_loop`): the state
is the arguments that the recursive calls change, the postcondition is the one the program
needs, and the induction hypothesis is a step spec of the recursive call. Two functions of the
workspace, which do nothing at run time, mark a loop for it when called in its body:

```rust
/// Marks the invariant of the loop it is called in: it holds at the start of every iteration.
fn lawful_invariant(_holds: bool) {}

/// Marks a number that every iteration of the loop it is called in decreases.
fn lawful_decreases(_measure: usize) {}
```

Without `lawful_decreases`, the measure is the sum of the lengths of the slices of the state.
Both arguments must be computed from the loop's variables without calls; Aeneas makes
arithmetic a call, so they are comparisons such as `count <= 100`. The test fixture counts the
switches that are on in a loop with an invariant, and `lawful_auto` proves its contract.

### Writing the proofs with an AI

A prompt for an agent working in the workspace:

~~~text
Prove the trait laws of the Lawful* implementations and the laws of package <package> with cargo
lawful. Read the README of cargo lawful, the trait laws, the laws and the code they call in Rust, and
the extraction in target/lawful/gen/<package>.

Run cargo lawful check -p <package> --artifacts <dir>. Without proofs, it writes Holds.lean and
Contracts.lean in <dir>/<Lib>, with lawful_auto where it closes a goal and skip elsewhere.
Write the proofs there, in as many files as you like (library <Lib>). Iterate with cargo lawful
prove -p <package> --artifacts <dir>, or faster on one file with cargo lawful prove -p <package>
--module <File>, which checks no law. Try lawful_auto on each lemma and have first; then step*, scalar_tac, simp only
with narrow lemma lists and the .eq_1 unfolding of loop definitions. Name huge instance terms
with abbrevs. Delegate hard independent lemmas with their statements fixed.

You may change one thing: when a goal is stuck on an opaque constant (FunsExternal.lean,
TypesExternal.lean) whose body the proof needs, add --include=<path> to charon in lawful.toml and
run cargo lawful check again. Change nothing else: no Rust code, no trait law, no -abstract-externals,
no models, no other option, no sorry, no axiom. If a trait law or law needs an opaque function to
return and no include helps, stop and report the function.

Done when cargo lawful prove -p <package> --artifacts <dir> reports Proved for every
implementation and law. Report the
includes you added and why, the lines of Lean, and what was hard.
~~~

### Models of dependencies

A model of a crate is a crate with the same name, module paths and signatures in safe Rust: Charon
translates it with `--translate-all-methods` and replaces the items of the real crate with its
items, so that Aeneas extracts the model like any other code. The Charon of `release` must have
`--models` (the `rust-models` branch of vicsn/charon). A model states in
`[package.metadata.model]` the versions of its crate it follows; `extract` refuses a package
that uses another version.

The models come from model directories. A model directory holds one model crate per directory
(`<dir>/<crate>/Cargo.toml`), or holds them in its subdirectory `models/`, as
[aeneas-models](https://github.com/vicsn/aeneas-models) does. Name the model directories in one
of these ways:

* `--models DIR` on the command line, once per directory, relative to the current directory. It
  replaces the `[[models]]` of `lawful.toml`, and uses each model that covers the locked
  versions.
* One `[[models]]` table per directory in `lawful.toml` (a single `[models]` table also works):
  * `path = "DIR"`, relative to the workspace root, or
  * `git = "URL"` and `rev = "COMMIT"`, which cargo lawful fetches once into
    `~/.cache/cargo-lawful/models/`.

A crate has at most one model. If two directories model the same crate, cargo lawful stops before
it builds or extracts anything and names the crate and both directories. To choose one, list
`crates` in the other directory's table.

`crates` in a `[[models]]` table lists the models to use; without it, cargo lawful uses each
model of the directory that covers every version of its crate the workspace locks. A changed model extracts
again.

## Requirements

Python 3.11+ on Unix, Git, the workspace's Rust toolchain, and elan with the Lean version in
`lean/lean-toolchain`. The rest is installed by

```sh
sh install.sh <release>      # the release that lawful.toml names, such as build-adc5eea
```

which fetches Charon and Aeneas of that release of [vicsn/aeneas](https://github.com/vicsn/aeneas)
into `~/.cache/hax/tools/aeneas/<release>/`, the Rust toolchain that `<release>/rust-toolchain` names
with its components, and elan when it is missing. Releases hold builds for Linux: elsewhere build
both from the fork and set `CHARON` and `AENEAS` to their paths. cargo lawful names this command
when a tool is missing.

Discovery uses private rustdoc JSON with `RUSTC_BOOTSTRAP` scoped to the documented crate. The
toolchain of the release needs its components, `miri` among them: Charon reads the standard
library that Miri builds, whose MIR is not optimized. Without it Charon would read rustc's, in which
calls such as `Ordering::is_lt` are inlined, so cargo lawful stops and names the command to run.

Lake fetches the pinned Aeneas library and Mathlib once into `~/.cache/cargo-lawful/lake/`, shared
by every workspace. Only the resolution of the dependencies and their first build write there, one
process at a time under a lock; after that, each output directory keeps its manifest, so builds of
several workspaces at once only read the shared packages. `XDG_CACHE_HOME` moves both caches.

## Tests

`tests/aeneas` is a workspace with a parent library, which states the trait law of `LawfulToggle` and a
law, and a child library, which implements the trait law for `Switch` and states a contract of
`toggle` and a law compiled only with `cfg(lawful)`, with the Lean proofs in `proofs/`. The
tests run `cargo lawful` on copies of it: the trait law and the laws are proved, the implementation
and the laws are discovered, `--laws-module` moves the laws, `--artifacts` is required, a
child that breaks the trait law fails, a false contract or law fails, and without the proofs
`lawful_auto` proves the contracts, the trait law and the laws.

```sh
python3 -m unittest discover -s tests -v
```

The workflow in `.github/workflows/tests.yml` runs them on Linux with `sh tests/ci.sh aeneas`, which
installs the tools they need.

## Rust verification tools

✅ means the linked workflow documents the feature. ❌ means the workflow omits it or
the documentation does not establish support. The experimental row shows design goals.

| Tool | Backend | Method specs | Custom trait laws | Native trait laws | Trait law checks | Impl discovery | Program extraction |
| --- | --- | :---: | :---: | :---: | :---: | :---: | :---: |
| **cargo-lawful** | Lean 4 | ❌ | ✅ | ✅ | ✅ | ✅ | ✅ |
| [Creusot][creusot] | Why3 | ✅ | ✅ | ❌ | ✅ | ❌ | ❌ |
| [Verus][verus] | Z3 | ✅ | ✅ | ❌ | ✅ | ❌ | ❌ |
| Verus + Charon/Aeneas (experimental proposal) | Z3, Lean 4 | ✅ | ✅ | ❌ | ✅ | ❌ | ✅ |
| [TraitInv][traitinv] | Kani | ❌ | ❌ | ❌ | ✅ | ❌ | ❌ |
| [Prusti][prusti] | Viper / SMT | ✅ | ❌ | ❌ | ❌ | ❌ | ❌ |
| [Flux][flux] | SMT | ✅ | ❌ | ❌ | ❌ | ❌ | ❌ |
| [VeriFast][verifast] | Symbolic execution / SMT | ✅ | ❌ | ❌ | ❌ | ❌ | ❌ |
| [RefinedRust (2026 extension)][refinedrust] | Rocq / Iris | ✅ | ❌ | ❌ | ❌ | ❌ | ✅ |
| [hax][hax] | Lean, F*, Rocq and others | ✅ | ❌ | ❌ | ❌ | ❌ | ✅ |
| [Keal][keal] | Lean 4 | ❌ | ❌ | ❌ | ❌ | ❌ | ✅ |
| [rocq-of-rust][rocq-of-rust] | Rocq | ❌ | ❌ | ❌ | ❌ | ❌ | ✅ |

- **Method specs** express preconditions, postconditions or refinements on Rust methods.
- **Custom trait laws** let authors state a property across calls that each implementation
  must prove, such as [toggling twice restores the original value](tests/aeneas/parent/src/lib.rs).
- **Native trait laws** let Rust tests run the same trait law as a predicate.
- **Trait law checks** generate proof obligations or test harnesses for the trait's trait laws on a
  given implementation. TraitInv checks predefined trait laws within Kani's bounds.
- **Impl discovery** automatically lists downstream implementations to check. cargo-lawful
  finds explicit, non-blanket `Lawful*` implementations in the selected packages.
- **Program extraction** translates Rust bodies into definitions in Lean or Rocq.

The proposed Verus fork would preserve trait specifications before erasure and prove them
in Lean against Rust bodies extracted by Charon and Aeneas. It would retain Verus's
[assumptions about unverified implementations][verus-external].

[creusot]: https://guide.creusot.rs/logic_functions/lemma_law.html
[verus]: https://verus-lang.github.io/verus/guide/traits.html
[verus-external]: https://verus-lang.github.io/verus/guide/external_trait_specifications.html
[traitinv]: https://www.andrew.cmu.edu/user/liminjia/research/papers/rust-vmcai24.pdf
[prusti]: https://github.com/prusti/prusti/blob/main/prusti-tests/tests/verify/fail/trait-contracts-refinement/refine-behavioural.rs
[flux]: https://github.com/flux-rs/flux/blob/main/tests/tests/neg/surface/trait-subtyping05.rs
[verifast]: https://github.com/verifast/verifast/blob/master/tests/rust/purely_unsafe/traits0_error.rs
[refinedrust]: https://doi.org/10.1145/3839484
[hax]: https://pereq.dev/hax/manual/
[keal]: https://github.com/QED-it/keal
[rocq-of-rust]: https://github.com/lawful-land/rocq-of-rust

## Future work

* `--transitive`: check the lawful implementations of the dependencies that a package reaches as
  well, such as Commonware's `N3f1` and `FixedEpocher` used by Tempo, by starting Charon from
  every implementation of a lawful trait in the translation. Rustdoc of the workspace does not
  show them, so each crate proves its own implementations (`cargo lawful check` in
  Commonware).
* Fewer assumptions: drop from `-abstract-externals` the functions that only calls no input
  reaches make, and assume of each function that it returns on the inputs the trait laws give it
  rather than on every input (a change to `#check_lawful`).
* Invariants and measures computed with arithmetic: `lawful_loop` takes the argument of a marker
  only when it is computed without calls.

## License

This project is dual licensed under the [MIT](LICENSE-MIT) and [Apache 2.0](LICENSE-APACHE)
licenses.
