# cargo lawful

A Cargo subcommand that finds every implementation of a `Lawful*` trait and every claim in a
workspace, extracts the production crate to Lean with Charon and Aeneas, and checks a proof of
every law of every implementation and of every claim.

A lawful trait is a Rust trait whose name starts with `Lawful`. Its laws are its provided methods
that return `bool` and that no other provided method calls: each returns `true` on every input
exactly when its property holds of the implementing type. An implementation supplies the required
methods and must not override a law. The trait may live in any crate, including a dependency;
the implementations must be in the workspace.

A claim is a function of a workspace package that returns `bool`, directly in a module whose path
ends with `formal::claims` (`--claims-module` names another): it returns `true` on every input
exactly when its property holds. Every function of such a module is a claim, so the module holds
nothing else; what the claims are stated in goes in its submodules.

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

![The flow of cargo lawful for a dependency that states laws and a client that implements them, colored by who audits each input](docs/audit.svg)

Only the colored inputs are trusted:

* **Once, for everyone:** the compiler, Charon, Aeneas, Lean, the statements of the checker
  (`lean/LawfulCheck/Check.lean` and `Prelude.lean`), and the models: Aeneas's library for the
  standard library, and [models of dependencies](#models-of-dependencies). Each is pinned, so a
  new pin or a new model needs a new audit. A [proof library](#proof-libraries) of another
  package adds nothing: it is that package's extraction and checked proofs.
* **By the library:** its laws, and the assumptions of its own implementations. Its clients reuse
  them.
* **By the client:** its implementations (what they override is part of the laws' statement) and
  their assumptions.

An *assumption* is an entry of `-abstract-externals` in `lawful.toml`: an opaque function
assumed to return on every input, with no panic, overflow or divergence. Aeneas already models
every function as a function of its arguments. See [Assumptions](#assumptions) for how `init`
derives them and how to audit one.

Everything else needs no review. An item that is neither extracted nor modeled becomes an
`opaque` constant, of which Lean knows only the type: proofs can assume nothing about it, so a
law that needs it fails rather than holds by accident. An *include* (`--include`) makes Charon
extract the item's body instead, which adds code to prove, not an assumption; it only relies more
on Charon and Aeneas, which are trusted already. The derived options, the extraction, the
[contracts](#contracts) and the proofs are checked by Lean ([What Lean checks](#what-lean-checks)),
so a wrong one fails. An AI can therefore write the proofs and choose the includes.

## What Lean checks

`prove` builds the proofs with the bundled checker. For each package, `#check_lawful <crate>`
fails unless every implementation leaves each law at the trait's body and has a theorem
`<impl>.<law>.holds` whose statement is exactly `lawful% <impl> <law>`, using only Lean's
standard axioms:

> For all parameters of the implementation and all arguments of the law, if each function of
> every trait implementation among them returns (`∀ x, f x ⦃ _ => True ⦄`), the law returns
> `ok true`.

The hypotheses take the abstracted functions of the assumptions too, which Aeneas passes as the
fields of a structure `Externals`. They are stated as specs, so Aeneas's `step*` steps over the
calls. `#check_claims <module>` fails unless every constant directly in the namespace of a module
of claims is a claim with a theorem `<claim>.holds` stating exactly `claim% <claim>`:

> For all arguments of the claim, if each function of every trait implementation among them
> returns, the claim returns `ok true`.

So a claim holds for every implementation of its traits whose functions return, and a loop in the
claim itself (which Aeneas extracts to a function `<claim>_loop` beside it) fails the check: move
it into a function of another module. `#check_contracts <crate>` checks a theorem
`<contract>.holds` of `claim% <contract>` for every contract the same way. A `sorry` or an error
fails the command. `Check.lean` states all this precisely.

## Commands

* `init` writes a `lawful.toml` when there is none, derives its assumptions, replacing those it
  had ([Assumptions](#assumptions)), and extracts with them. It lists the opaque functions of
  dependencies in `opaque-<package>.txt`. First it scaffolds the implementations: a `Lawful*`
  trait's base is its first supertrait that is not lawful (`Block` for `LawfulBlock`), and for
  each type that implements the base of a trait of the selected packages or their
  dependencies but not the trait, it writes an implementation whose required methods are
  `todo!()`, so its laws cannot be proved until they are filled in. The template goes into a
  module `formal` beside the type when the type's crate depends on the trait's crate, and after
  the trait otherwise. A generic implementation keeps the generics and where clause of the
  implementation of the base. Traits without a base are listed for a human to implement.
* `track-claims` records, with private rustdoc JSON, every local, non-blanket implementation of a
  `Lawful*` trait in the selected packages, their claims and their [contracts](#contracts), in
  `manifest.json`. Packages with neither an implementation nor a claim are skipped.
* `extract` translates each such package with Charon, starting from its lawful implementations,
  contracts and modules of claims and swapping in the [models](#models-of-dependencies), then
  with Aeneas into `gen/<package>/`, repairing each failure with a
  [derived option](#what-cargo-lawful-derives) until Lean builds the extraction. For a package
  without proofs, it writes `Holds.lean` with one goal per law and claim and `Contracts.lean` with
  one per contract, tried with [`lawful_auto`](#automation); it adds the goals of new contracts
  to an existing `Contracts.lean`.
* `prove` builds the proofs against the fresh extraction ([What Lean checks](#what-lean-checks)).
* `status` reports whether the extraction and the proofs are current.
* `check` runs `track-claims`, `extract` and `prove` in order and stops on the first
  failure.

Each command requires the directory of the proofs, `--artifacts PATH` or `artifacts` of
`lawful.toml`, and accepts
`--output-dir PATH` for a dedicated empty or previously initialized directory for everything
else. The default is Cargo's target directory plus `lawful/`. The extraction is written there
only: it is derived, so a workspace does not commit it. `--claims-module PATH` (default
`formal::claims`) names the modules of claims by the end of their path. Stderr shows a progress
bar for each step on a terminal, then one line per implementation, `Proved <trait> for <type>`,
and one per claim, `Proved claim <path>`, or `Failed` when the check rejects it. The output of
Cargo, Charon, Aeneas and Lake goes to `lawful.log` in the output directory; a failing step also
prints its last lines or the Lean errors. `-v` shows all of it, and `--json` prints the result
as JSON on stdout.

Every compilation of cargo lawful (rustdoc and Charon) sets `--cfg lawful`, so code needed only for
the proofs, such as the modules of claims, can be compiled with `#[cfg(lawful)]`. Declare it to
the `unexpected_cfgs` lint with `check-cfg = ["cfg(lawful)"]`. It also caps lints at warnings
(`--cap-lints warn`), so that a workspace that denies warnings, such as code only the proofs use,
still extracts.

## Configuration

What cargo lawful can derive and what needs no review lives in its output directory
(`target/lawful/`): `derived.json` and the extraction. The proofs, which need no review either
but are costly to write again, live in the directory of the proofs. `lawful.toml` at the
workspace root holds the rest: the assumptions, which need an audit, and the includes, which
depend on the proofs.

```toml
version = "0.14.2"              # the version of cargo lawful (cargo lawful --version)
artifacts = "verification"      # optional: the directory of the proofs, unless --artifacts names one
charon = [                      # includes: bodies the proofs read (full crate names)
  "--include=my_codec::decode",
]
aeneas = [                      # assumptions, audited; derived by init
  "-abstract-externals", "my_codec::hash",
]

# Optional, instead of what cargo lawful derives:
release = "build-20db1d0"       # the vicsn/aeneas build of Charon and Aeneas
features = ["lawful"]           # the features that compile the implementations
lean-models = "lean/models"     # a Lake package of Lean models (trusted)
[models]                        # models in safe Rust (trusted): path, or git and rev
git = "https://github.com/vicsn/aeneas-models"
rev = "55c9d999732a28f479573c937f88b3dacb965f74"
crates = ["bytes"]
[package.my-crate]              # for one package: options added to those above, and its features
charon = ["--include=my_dep::parse"]
aeneas = ["-abstract-externals", "my_dep::digest"]
features = ["fuzzing"]
proofs-from = ["my-kernel"]     # workspace packages whose proof libraries it reuses
```

A table `[package.<name>]` keeps the includes and the assumptions of one package apart from
those of the others: each extraction uses only its own (`init` writes the assumptions it derives
to the workspace's `aeneas`). `charon` may also hold `--start-from` of implementations of lawful
traits in dependencies, which rustdoc of the workspace does not show (see
[Future work](#future-work)). `proofs-from` names the [proof libraries](#proof-libraries) the
package's proofs reuse.

### Proof libraries

A package can build on the extraction and the proved lemmas of another package of the workspace
that it depends on, such as a protocol on a kernel of formal models that several protocols share:

```toml
[package.protocol]
proofs-from = ["kernel"]
```

The kernel is then extracted on its own, from its own compilation, and Aeneas writes the Lean
name of each of its items to `<output>/gen/kernel/translation.json` (`-emit-json`, which only
the extraction of a proof library runs). The
extraction of the protocol reads that manifest (`-external-names`) and imports
`Kernel.Gen.Funs` in every generated file, so it calls `kernel.bump`, matches on
`kernel.Side.Below` and so on instead of extracting them again: `<output>/gen/protocol` declares
none of the kernel's items. The proofs of the protocol may import the kernel's library,
`import Kernel.Bump` for one module or `import Kernel` for all of it, and apply its lemmas, which
are about the very definitions the protocol calls. Without `proofs-from`, the protocol extracts
its own copy of what it uses of the kernel, under the same Lean names, which clash with the
kernel's library.

Selecting the protocol (`-p protocol`) selects the kernel too: it is extracted first and its
proofs are checked with the protocol's, so a lemma the protocol uses is proved. A package of
`proofs-from` is extracted even without laws or claims, from the items that the `--start-from`
options of its `charon` name, or else from all of its items. A library may reuse libraries
itself; the package reusing it reads all their manifests.

This trusts nothing new. The manifest is written by Aeneas from the same translation as the
library's Lean, and Lean checks every use: a name that does not exist or a definition whose type
differs fails the build. One condition is checked rather than trusted: the library's extraction
compiles the code the reusing package compiles. Both set `--cfg lawful`, and `extract` stops
unless Cargo enables the same features of the library in the build of the reusing package
(`cargo tree`) as in the library's own extraction (its `features`), not counting `default`
unless the library's code tests `feature = "default"` itself.

The same holds of the library's traits and generic functions: an implementation of a trait of
the kernel in the protocol is an instance of the kernel's structure (`kernel.Machine Halt`,
with its parent clauses, constants and the kernel's `kernel.Machine.first.default` for a
provided method), and a call of the kernel's `twice<M: Machine>` is `kernel.twice` applied to
that instance. `-emit-json` does not list the items of a trait, so cargo lawful adds them to the
manifest (`trait_items`), from the library's translation and the fields of the Lean structure of
each trait. Charon translates a provided method in an implementation only where the crate uses
it, so the protocol's extraction starts from each provided method that the kernel's structure
has a field for. The extraction of the protocol never repairs an item of the kernel's manifest by
hiding or leaving it opaque: it stops with the failure instead.

#### Libraries outside the workspace

`proofs-from` may also name a package outside the workspace, such as a kernel in another
repository that the workspace depends on by Git or path:

```toml
[package.app]
proofs-from = ["commonware-formal"]

[library.commonware-formal]       # optional: where its proofs are, relative to this workspace
artifacts = "vendor/proofs"
```

cargo lawful takes the library's source where Cargo resolves it (`cargo metadata`: the Git
checkout, the path or the registry package), and its proofs from the repository's own
`lawful.toml`, the nearest above the library's manifest: the library `<Lib>` of its
`artifacts`, unless `[library.<name>] artifacts` names another directory. It extracts the
library in this workspace, as Cargo compiles it here (`charon cargo -- -p <library>`, with the
features this workspace's build enables), with the Charon and Aeneas options that the
repository's `lawful.toml` gives it (its `charon` and `aeneas`, and those of its
`[package.<library>]`, including `proofs-from`), and checks the repository's proofs against
that extraction like those of the workspace: `Proved claim` lines for the library's claims mean
the proofs hold of the code this workspace compiles. It neither scaffolds nor changes those
proofs, and refuses a library whose `lawful.toml` names another `release`. The library's
sources are inputs of the extraction, so a change of a path dependency extracts again. The
trusted base is unchanged: the repository's `aeneas` assumptions (`-abstract-externals`) of
the library become assumptions of this workspace's proofs and need the same audit as its own.

The library extracts its items from its own compilation, where Charon reads the MIR of the crate
it compiles. Code of another crate, which `--include` extracts, comes from the optimized MIR of
its metadata, on which Aeneas can fail where the crate itself extracts (`There should be no
bottoms in the value`). The reusing package needs only the signatures of the library's
functions and the declarations of its types, so the library's bodies are never extracted from
its metadata.

A function of the library that the reusing package calls must not be one of the library's
`-abstract-externals`, which take the library's structure `Externals` as an argument that the
reusing package does not pass; Lean rejects such a call. Items of the library outside its
extraction, such as a function its claims do not reach, are extracted by the reusing package as
before, from the library's metadata, and declared under their own names.

### What cargo lawful derives

* `release`: the build this version of cargo lawful pins (`build-rust-models.local`).
* `features`: the features named `formal` or `lawful` of the workspace's packages, unless the
  package's table names its own.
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
with the failures it cannot repair. Each option is sound ([What is trusted](#what-is-trusted)):
a hidden trait only drops clauses. The derived
options are kept in `<output>/derived.json` for the next extraction; changing the Charon
options, release, features or models of `lawful.toml`, `Cargo.lock` or the version of cargo
lawful derives them again.

### Assumptions

A law that calls an opaque function on some input returns `true` only if that function returns,
so the assumptions a law needs are the opaque functions it reaches. `init` derives them: Charon
translates the crate with `--monomorphize` from the lawful implementations (the Charon of vicsn's
`rust-models` branch starts from the methods of a trait implementation in this mode), so that
each call resolves to the function it runs and only what the laws reach is translated, from an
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

Every opaque function on the path of a law needs an include or an assumption, and the two pull
against each other. An include brings in the body with everything it calls, often more opaque
functions that need the same choice: the `PartialEq` of Tempo's `BlockBody` compares every
transaction, so including it would mean extracting keccak and every transaction encoding, and it
is assumed instead. An assumption makes the proof shallow but the law weaker, and it only says
that a function returns: a law that depends on what a function computes, such as Tempo's laws
on alloy-rlp's header decoding, needs the include, perhaps with a [contract](#contracts) on it.
So include what a law depends on and what is small to prove, such as an error conversion whose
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
   `agrind`, `grind`, `aesop` or a case split on the Boolean atoms, or fails.

`extract` tries it on every law and contract of a package without proofs, and keeps what it
closes. On the block encoding of Tempo, without hints, it closed 22 of the 75 lemmas of a
hand-written proof and 77 of its 101 `have` steps; aesop alone closed 11 lemmas, and Duper and
lean-auto none that it did not. It also proves four contracts there, among them the bounds of
`alloy_rlp`'s `Header::decode`. Use it on each lemma and `have` before writing a proof by hand.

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

A contract is a proof obligation, not an assumption ([What Lean checks](#what-lean-checks)).
`extract` writes `Contracts.lean` with the theorem of every contract (or adds those it lacks),
tries `lawful_auto` on
them again and again while it closes more, and after each writes
`@[step] theorem <contract>.spec : contract_spec% <contract>`: the contract as a step spec of the
function it calls first, `f xs ⦃ r => k r = ok true ⦄` with the precondition as a hypothesis,
which `step*` uses in the proofs of the other contracts and of the laws.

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
Prove the laws of the Lawful* implementations and the claims of package <package> with cargo
lawful. Read the README of cargo lawful, the laws, the claims and the code they call in Rust, and
the extraction in target/lawful/gen/<package>.

Run cargo lawful check -p <package> --artifacts <dir>. Without proofs, it writes Holds.lean and
Contracts.lean in <dir>/<Lib>, with lawful_auto where it closes a goal and skip elsewhere.
Write the proofs there, in as many files as you like (library <Lib>). Iterate with cargo lawful
prove -p <package> --artifacts <dir>, or faster with lake env lean <Lib>/File.lean in
target/lawful/lean, then copy the file back. Try lawful_auto on each lemma and have first; then step*, scalar_tac, simp only
with narrow lemma lists and the .eq_1 unfolding of loop definitions. Name huge instance terms
with abbrevs. Delegate hard independent lemmas with their statements fixed.

You may change one thing: when a goal is stuck on an opaque constant (FunsExternal.lean,
TypesExternal.lean) whose body the proof needs, add --include=<path> to charon in lawful.toml and
run cargo lawful check again. Change nothing else: no Rust code, no law, no -abstract-externals,
no models, no other option, no sorry, no axiom. If a law or claim needs an opaque function to
return and no include helps, stop and report the function.

Done when cargo lawful prove -p <package> --artifacts <dir> reports Proved for every
implementation and claim. Report the
includes you added and why, the lines of Lean, and what was hard.
~~~

### Models of dependencies

A model of a crate is a crate with the same name, module paths and signatures in safe Rust: Charon
translates it with `--translate-all-methods` and replaces the items of the real crate with its
items, so that Aeneas extracts the model like any other code. The Charon of `release` must have
`--models` (the `rust-models` branch of vicsn/charon). A model states in
`[package.metadata.model]` the versions of its crate it follows; `extract` refuses a workspace
that locks another version.

## The Anneal backend

With `backend = "anneal"`, [Anneal](https://github.com/google/anneal) checks the laws on the
semantics of the crate's MIR instead of an Aeneas extraction:

```toml
version = "0.14.2"
backend = "anneal"
release = "0.2.0-alpha.18"   # the cargo-anneal version, which must be on PATH
anneal = []                  # extra options of cargo anneal verify
```

Each law of each implementation is one Anneal unit: the law instantiated for the implementing type
(`--instantiate`). `extract` captures each with Anneal and writes its specification, that the law returns `true`
and does not diverge on every valid argument list, in the MIR profile the capture uses (v1 or
v2), with the captured program (`Captured.lean`) and the claim to prove (`Expected.lean`)
beside it in `<output>/gen/<package>/<Trait>-for-<Type>/<law>/`. It opens
`<artifacts>/<Lib>/<Trait>-for-<Type>/<law>/Proof.lean` for a law without a proof. A proof may import
only modules Anneal pins, such as `Anneal.MirWp`, and no `Init`.
`prove` runs `cargo anneal verify` on each and keeps its receipt and artifacts in the output
directory. The laws are the provided methods of the trait that return `bool`; Anneal checks
no claims. Anneal checks only
crates without dependencies on x86-64 Linux, within its supported subset of Rust, so the trait
and its implementations must be in the same crate.

## Requirements

Python 3.11+ on Unix, Git, the workspace's Rust toolchain, and elan with the Lean version in
`lean/lean-toolchain`. Discovery uses private rustdoc JSON with `RUSTC_BOOTSTRAP` scoped to the
documented crate. Lake fetches the pinned Aeneas library and Mathlib once into
`~/.cache/cargo-lawful/lake/`, shared by every workspace. Charon and Aeneas come from
`~/.cache/hax/tools/aeneas/<release>/`, or set `CHARON` and `AENEAS` to their paths.

## Tests

`tests/aeneas` is a workspace with a parent library, which states the law of `LawfulToggle` and a
claim, and a child library, which implements the law for `Switch` and states a contract of
`toggle` and a claim compiled only with `cfg(lawful)`, with the Lean proofs in `proofs/`. The
tests run `cargo lawful` on copies of it: the law and the claims are proved, the implementation
and the claims are discovered, `--claims-module` moves the claims, `--artifacts` is required, a
child that breaks the law fails, a false contract or claim fails, and without the proofs
`lawful_auto` proves the contracts, the law and the claims. `tests/anneal` is the same law with the parent and the child as two
modules of one crate, for the Anneal backend; its tests are skipped without `cargo-anneal`.
`tests/library` is a workspace with a kernel, whose proof library proves a lemma about
`kernel::bump`, and a protocol with `proofs-from = ["kernel"]`, whose claim is proved with that
lemma; its tests check that the protocol's extraction names the kernel's definitions, that
without `proofs-from` the two extractions clash, and that `proofs-from` needs a dependency with
the same features. `tests/client` is a workspace whose app depends on that kernel by path, from
outside the workspace: its tests check that the kernel's proofs, found through
`tests/library/lawful.toml` or `[library.kernel]`, are checked and reused, and that a broken
kernel proof fails the app.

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

## License

This project is dual licensed under the [MIT](LICENSE-MIT) and [Apache 2.0](LICENSE-APACHE)
licenses.
