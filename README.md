# cargo lawful

A Cargo subcommand that finds every implementation of a `Lawful*` trait in a workspace, extracts
the production crate to Lean with Charon and Aeneas, and checks a proof of every law of every
implementation.

A lawful trait is a Rust trait whose name starts with `Lawful`. Its laws are its provided methods
that return `bool` and that no other provided method calls: each returns `true` on every input
exactly when its property holds of the implementing type. An implementation supplies the required
methods and must not override a law. The trait may live in any crate, including a dependency;
the implementations must be in the workspace.

```sh
chmod +x cargo-lawful
export PATH="$PWD:$PATH"
cd /path/to/workspace
cargo lawful check            # the whole workspace
cargo lawful check -p crate   # only the given packages (repeatable)
```

![The flow of cargo lawful for a dependency that states laws and a client that implements them, colored by who audits each input](docs/audit.svg)

Only the colored inputs are trusted. The toolchain, the checker's statements and the models are
audited once and pinned. A library's laws, and the assumptions its own implementations make, are
audited by its maintainers; its clients reuse them. A client audits its implementations and
their assumptions. Everything green is generated or proved and needs no review: a wrong one fails
the check.

## Commands

* `init` writes a `lawful.toml` when there is none and derives its `-abstract-externals` (see
  [Assumptions](#assumptions)), replacing those it had, then extracts with them. It lists the
  opaque functions of dependencies in `opaque-<package>.txt`.
* `track-claims` runs rustdoc (private items, JSON) on each selected package and records every
  local, non-blanket implementation of a `Lawful*` trait in `manifest.json`: trait, implementing
  type, span and overridden methods, and its contracts (see [Contracts](#contracts)). Packages without one are skipped.
* `extract` translates the models of `[models]` with Charon, checks that each models the version
  of its crate that `Cargo.lock` holds, and runs Charon on each such package, starting from
  `{impl <trait> for _}` for each of its lawful traits, including the module of each lawful
  trait of another crate (whose provided methods are the laws), and replacing the modeled crates with
  their models (`--models`), then Aeneas, and writes the Lean definitions to `gen/<package>/`. Items
  that Aeneas neither extracts nor models become `opaque` constants. For a package without proofs
  yet it writes `Holds.lean` with a goal for each law, from `#lawful_roster`, first tried with
  `lawful_auto` (see [Automation](#automation)): the goals it closes are proved, the others are
  left open. It builds
  the extraction with Lean, and repairs each failure of Charon, Aeneas or Lean with a derived
  option (see [What cargo lawful derives](#what-cargo-lawful-derives)).
* `prove` assembles one Lake project from the bundled checker, the Lean models, and each package's
  proofs with its fresh extraction in `Gen/`, and builds it. The root module of each package runs
  `#check_lawful <crate>`, which fails unless every implementation leaves each law at the trait's
  body and has a theorem `<impl>.<law>.holds` of exactly its statement, using only Lean's
  standard axioms. A `sorry` or an error fails the command.
* `status` reports whether the extraction and the proofs are current.
* `check` runs `track-claims`, `extract` and `prove` in order and stops on the first
  failure.

Each command accepts `--output-dir PATH` for a dedicated empty or previously initialized
directory. The default is Cargo's target directory plus `lawful/`. Stderr shows a progress bar
for each step on a terminal, then one line per implementation: `Proved <trait> for <type>`, or
`Failed` when `#check_lawful` rejects it. The output of Cargo, Charon, Aeneas and Lake goes to
`lawful.log` in the output directory; a failing step also prints its last lines or the Lean
errors. `-v` shows all of it, and `--json` prints the result as JSON on stdout. When a
package's proofs live in the repository, `extract` reports whether a committed `Gen/` beside
them matches the fresh extraction.

## Configuration

What cargo lawful can derive automatically and what needs no audit lives in its output directory
(`target/lawful/`), not in the repository: the derived options in `derived.json`, the extraction,
and the proofs, which `#check_lawful` checks. `lawful.toml` at the workspace root holds the rest:
what needs an audit, such as the assumptions (`-abstract-externals`), which `init` derives but a
human reviews, and what cannot be derived, such as the bodies the proofs read (`--include`):

```toml
# The version of cargo lawful this configuration is for (cargo lawful --version).
version = "0.11.0"
# Options of Charon that cargo lawful does not derive: the bodies of functions of dependencies
# that the proofs read (full crate names, no crate::).
charon = [
  "--include=my_codec::decode",
]
# Options of Aeneas: the opaque functions that the laws assume deterministic and returning on
# every input, each an assumption to review. Each is also left opaque. Derived by init.
aeneas = [
  "-abstract-externals", "my_codec::hash",
]

# Optional, instead of what cargo lawful derives:
# The vicsn/aeneas build whose Charon and Aeneas extract the crates.
release = "build-20db1d0"
# Features that compile the implementations, in each package that has them.
features = ["lawful"]
# A Lake package of Lean models of third-party items (trusted).
lean-models = "lean/models"
# Models of dependencies in safe Rust (trusted), from a checkout of
# https://github.com/vicsn/aeneas-models (path) or a commit of it (git and rev).
[models]
git = "https://github.com/vicsn/aeneas-models"
rev = "55c9d999732a28f479573c937f88b3dacb965f74"
crates = ["bytes"]
# Lean proof directories in the repository. Default: <output>/proofs/<package>.
[proofs]
my-crate = "lean/proofs/MyCrate"
```

### What cargo lawful derives

* `release`: the build this version of cargo lawful pins (`build-rust-models.local`).
* `features`: the features named `formal` or `lawful` of the workspace's packages.
* `[models]`: the models of [aeneas-models](https://github.com/vicsn/aeneas-models), at the
  commit this version pins, that cover every version of their crate the workspace locks.
* The module of each lawful trait of another crate (`--include`), whose provided methods are the
  laws, and `--opaque` for each function of `-abstract-externals`.
* The Charon options that make the extraction go through. `extract` repairs each failure of
  Charon, Aeneas, or Lean on the extraction with one option and extracts again, until Lean
  builds the extraction:

| Failure | Option |
| --- | --- |
| Anything in a dependency, the first time | `--opaque=<crate>::*`: the laws use most dependencies only through signatures |
| A trait declaration Lean rejects, or a trait whose clauses Charon cannot find | `--hide-traits=<trait>` |
| Code that reads the fields of an opaque type | `--include=<type>` |
| An instance defined by a provided method that is opaque (`impl_def: could not resolve recursive fields`) | `--include=<trait>::<method>` |
| An implementation in the crate under proof, of a trait that is not lawful | `--hide-traits=<trait>` |
| A closure or an implementation of a standard library trait in the crate under proof, or a use of a standard library item Aeneas does not translate | `--opaque=<item>` |
| Anything else in a dependency | `--opaque=<item>` |

It blames the item where a failure arises, not the items that fail because they use it, never
leaves opaque a function of the crate under proof or an item where extraction starts, and stops
with the failures it cannot repair. Each option is sound: an opaque item becomes an `opaque`
constant, about which proofs assume nothing, and a hidden trait only drops clauses. The derived
options are kept in `<output>/derived.json` for the next extraction; changing the Charon
options, release, features or models of `lawful.toml`, `Cargo.lock` or the version of cargo
lawful derives them again.

What stays in `lawful.toml`:

* `-abstract-externals`, derived by `init` and reviewed (see [Assumptions](#assumptions));
* `--include` of functions of dependencies whose bodies a proof needs. It needs no audit, as it
  adds no assumption, but it depends on the proofs, so it is chosen while proving, by whoever
  writes the proofs (see [Writing the proofs with an AI](#writing-the-proofs-with-an-ai));
* `--start-from` of implementations of lawful traits in dependencies, which rustdoc of the
  workspace does not show (see [Future work](#future-work)).

### Assumptions

Each function of `-abstract-externals` becomes a field of a structure `Externals`, and each law
is proved for every value of it whose functions return `ok` on every input. Aeneas models
every opaque function as a function of its arguments; what the list adds is the assumption
that each of its functions returns: no panic, no overflow and no divergence. A function the laws
call on some input must return for the law to return `true`, so the list a law needs is the
opaque functions it reaches. `init` derives it: Charon translates the crate with `--monomorphize`
from the lawful implementations (the Charon of vicsn's `rust-models` branch starts from the
methods of a trait implementation in this mode), so that each call resolves to the function it
runs and only what the laws reach is translated, from an extraction without the old list. The
opaque functions of that translation are the list, less those of the standard library (modeled
in Aeneas's library) and of the modeled crates. The standard library also calls back into the
crate (`PartialEq::ne` calls `eq`), which a translation that leaves its bodies opaque misses, so
`init` translates a second time with them and adds the opaque functions that code outside the
standard library calls there. A function the derivation still misses stays an `opaque`
constant, of which nothing is assumed: the proof of a law that needs it fails rather than
assumes too much. The list may keep a function that is called only where no input
reaches: proving the law does not need that one.

To audit an entry, find the function (`Externals` in `<output>/gen/<package>/Types.lean` lists
them with their types), and check that it and what it calls read no hidden state (globals,
`Cell`, randomness, time, I/O) and cannot panic on any input, including overflow, indexing and
`unwrap`. Or remove the assumption: `--include` the function and prove that it returns.

Includes and assumptions pull against each other. Every opaque function on the path of a law
needs one of the two. An include turns it into code to prove, which adds no assumption and needs
no review. An entry of `-abstract-externals` turns it into an assumption, which makes the proof
shallow but weakens the law and needs an audit. Fewer assumptions mean more includes, and an
include brings in the function's body with everything it calls, often more opaque functions that
need the same choice: the `PartialEq` of Tempo's `BlockBody` compares every transaction, so
proving that it returns would mean extracting keccak and every transaction encoding, and it is
assumed instead. More assumptions mean shorter proofs of weaker laws. And an assumption only says
that a function returns: a law that depends on what a function computes, such as Tempo's laws on
alloy-rlp's header decoding, needs the include, perhaps with a [contract](#contracts) on it. So
include what a law depends on and what is small to prove, such as an error conversion whose body
is `ok source`; assume what is deep and only has to return.

### Automation

`LawfulCheck.Auto` (checked, not trusted) has the tactic `lawful_auto`, which tries to close a
goal about the extraction without help:

1. A goal `∃ v, f = ok v`, `∃ v, f = ok v ∧ P v` or `f = ok v` becomes a spec, which Aeneas's
   `step*` uses.
2. It unfolds the extracted definitions in the goal, then `step*` steps through the program with
   the `@[step]` specs and the hypotheses in spec form.
3. Where `step*` stops, it unfolds the models of Rust functions of the Aeneas library and runs
   `step*` again (twice).
4. It closes each goal left with `scalar_tac`, `simp_all`, `agrind`, `grind` or `aesop`, or fails.

The statement of a law assumes of each function of an abstracted trait implementation that it
returns, as a spec (`∀ x, f x ⦃ _ => True ⦄`, which holds exactly when `f x` returns `ok`), so
`step*` steps over its calls.

`extract` tries it on every law of a package without proofs, and the goals it closes are proved.
On the block encoding of Tempo, without hints, it closed 22 of the 75 lemmas of a hand-written
proof and 77 of its 101 `have` steps; aesop alone closed 11 lemmas, and Duper and lean-auto
none that it did not. Use it on each lemma and `have` before writing a proof by hand.

### Contracts

A contract states in Rust what a function the laws call returns, so that the proofs of the laws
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

A contract is a proof obligation, not an assumption, so it needs no review: a wrong one fails.
`extract` starts Charon from each contract too, and `#check_contracts <crate>` (in
`LawfulCheck.Contract`, checked) fails unless every contract has a theorem `<contract>.holds` of
the statement of a claim (`claim% <contract>`) with Lean's standard axioms. When the proofs have
no `Contracts.lean`, `extract` writes one with the theorem of every contract, tried with
`lawful_auto` again and again while it closes more. After each contract it writes
`@[step] theorem <contract>.spec : contract_spec% <contract>`: the contract as a step spec of the
function it calls first, `f xs ⦃ r => k r = ok true ⦄` (with the precondition as a hypothesis),
which `step*` uses in the proofs of the other contracts and of the laws. On Tempo's block
encoding, `lawful_auto` proves the three contracts, one of which calls functions that only the
assumptions describe.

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

The proofs need no review: `#check_lawful` accepts only a theorem of exactly each law that uses
Lean's standard axioms, so an AI can write them. An option that makes Charon extract more
(`--include`) adds no assumption either: without it the item is an `opaque` constant, of
which proofs may assume nothing, and with it the item is its own translated body. The body only
adds code whose translation Charon and Aeneas, already trusted, are relied on to get right. A
prompt for an agent working in the workspace:

~~~text
Prove the laws of the Lawful* implementations of package <package> with cargo lawful.

The laws are the provided bool methods of the Lawful* traits (claim_* and others). For each
implementation, #check_lawful requires a theorem <instance>.<law>.holds stating
lawful% <instance> <law>: that the law returns ok true on every input, for every behavior of the
functions named in -abstract-externals that returns. Read the laws and the code they call in
Rust, the README of cargo lawful, and the generated Lean in target/lawful/gen/<package>.

Setup: run cargo lawful check -p <package>. It extracts the crate and, without proofs, writes
target/lawful/proofs/<package>/Holds.lean with one goal per law: lawful_auto where it closes
the law, an open goal (skip) elsewhere. Write the proofs in
that directory, in as many files as you like; the Lean library is <Lib> and the extraction is
<Lib>.Gen.Funs and <Lib>.Gen.Types.

Iterate: cargo lawful prove -p <package> builds the proofs against the extraction without
extracting again. For faster turns, build single files in target/lawful/lean (lake build
<Lib>.File, or lake env lean <Lib>/File.lean) and copy them back to the proofs directory, which
prove copies over target/lawful/lean. Try lawful_auto on each lemma and have first. Aeneas's
step* and scalar_tac, simp only with narrow
lemma lists, and the .eq_1 unfolding of loop definitions help; name huge instance terms with
abbrevs. Delegate hard independent lemmas with their statements fixed.

You may change the extraction in one way: when a proof needs the body of a function or the
definition of a type that the extraction leaves opaque (a goal stuck on a constant of
FunsExternal.lean or TypesExternal.lean), add --include=<path> to charon in lawful.toml and run
cargo lawful check again. An include adds no assumption. Do not change anything else: no Rust
code, no law, no -abstract-externals (each is an assumption that a function returns, for a
human to review), no models, and no other option. If a law needs an opaque function to return
and no include makes the proof go through, stop and report the function. No sorry, no axiom.

Done when cargo lawful prove -p <package> reports Proved for every implementation. Report the
includes you added and why, the lines of Lean, and what was hard.
~~~

### Models of dependencies

A model of a crate is a crate with the same name, module paths and signatures in safe Rust: Charon
translates it with `--translate-all-methods` and replaces the items of the real crate with its
items, so that Aeneas extracts the model like any other code. The Charon of `release` must have
`--models` (the `rust-models` branch of vicsn/charon). A model states in
`[package.metadata.model]` the versions of its crate it follows; `extract` refuses a workspace
that locks another version.

The name of a proof directory is the name of its Lean library (by default the crate name in
CamelCase). Its modules import the extraction as `<Lib>.Gen.Funs`.

## The Anneal backend

With `backend = "anneal"`, [Anneal](https://github.com/google/anneal) checks the laws on the
semantics of the crate's MIR instead of an Aeneas extraction:

```toml
version = "0.11.0"
backend = "anneal"
release = "0.2.0-alpha.18"   # the cargo-anneal version, which must be on PATH
anneal = []                  # extra options of cargo anneal verify

[proofs]
my-crate = "proofs"
```

Each law of each implementation is one Anneal unit: the law instantiated for the implementing type
(`--instantiate`). `extract` captures each with Anneal and writes its specification, that the law returns `true`
and does not diverge on every valid argument list, in the MIR profile the capture uses (v1 or
v2), with the captured program (`Captured.lean`) and the claim to prove (`Expected.lean`)
beside it in `<output>/gen/<package>/<Trait>-for-<Type>/<law>/`. It opens
`<proofs>/<Trait>-for-<Type>/<law>/Proof.lean` for a law without a proof. A proof may import
only modules Anneal pins, such as `Anneal.MirWp`, and no `Init`.
`prove` runs `cargo anneal verify` on each and keeps its receipt and artifacts in the output
directory. The laws are the provided methods of the trait that return `bool`. Anneal checks only
crates without dependencies on x86-64 Linux, within its supported subset of Rust, so the trait
and its implementations must be in the same crate.

## Requirements

Python 3.11+ on Unix, Git, the workspace's Rust toolchain, and elan with the Lean version in
`lean/lean-toolchain`. Discovery uses private rustdoc JSON with `RUSTC_BOOTSTRAP` scoped to the
documented crate. Lake fetches the pinned Aeneas library and Mathlib once into
`~/.cache/cargo-lawful/lake/`, shared by every workspace. Charon and Aeneas come from
`~/.cache/hax/tools/aeneas/<release>/`, or set `CHARON` and `AENEAS` to their paths.

## Tests

`tests/aeneas` is a workspace with a parent library, which states the law of `LawfulToggle`, and
a child library, which implements it for `Switch` and states a contract of `toggle`, with the
Lean proofs in `proofs/`. The tests
run `cargo lawful` on copies of it: the law is proved, only the child is discovered, a child that
breaks the law fails, a false contract fails, and without the proofs `lawful_auto` proves the
contract and the law. `tests/anneal` is the same law with the parent and the child as two
modules of one crate, for the Anneal backend; its tests are skipped without `cargo-anneal`.

```sh
python3 -m unittest discover -s tests -v
```

The workflow in `.github/workflows/tests.yml` runs both on Linux with `sh tests/ci.sh aeneas`
and `sh tests/ci.sh anneal`, which install the tools they need.

## Rust verification tools

✅ means the linked workflow documents the feature. ❌ means the workflow omits it or
the documentation does not establish support. The experimental row shows design goals.

| Tool | Backend | Method specs | Custom trait laws | Native laws | Law checks | Impl discovery | Program extraction |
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
- **Native laws** let Rust tests run the same law as a predicate.
- **Law checks** generate proof obligations or test harnesses for the trait's laws on a
  given implementation. TraitInv checks predefined laws within Kani's bounds.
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
[rocq-of-rust]: https://github.com/formal-land/rocq-of-rust

## Future work

* `--transitive`: check the lawful implementations of the dependencies that a package reaches as
  well, such as Commonware's `N3f1` and `FixedEpocher` used by Tempo, by starting Charon from
  every implementation of a lawful trait in the translation. Rustdoc of the workspace does not
  show them, so today each crate proves its own implementations (`cargo lawful check` in
  Commonware), and a workspace that wants them checked again names them with `--start-from`.
* Fewer assumptions: drop from `-abstract-externals` the functions that only calls no input
  reaches make, and assume of each function that it returns on the inputs the laws give it
  rather than on every input (a change to `#check_lawful`).
* Invariants and measures computed with arithmetic: `lawful_loop` takes the argument of a marker
  only when it is computed without calls.

## Trusted base

The compiler, Charon, Aeneas, Lean, the checker in `lean/LawfulCheck/Check.lean` and
`Prelude.lean`, the Rust and Lean models, and the functions listed in `-abstract-externals`, which
are assumed to return.

## License

This project is dual licensed under the [MIT](LICENSE-MIT) and [Apache 2.0](LICENSE-APACHE)
licenses.
