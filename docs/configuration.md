# Configuration

What cargo lawful can derive and what needs no review lives in its output directory
(`target/lawful/`): `derived.json` and the extraction. The proofs, which need no review either
but are costly to write again, live in the directory of the proofs. `lawful.toml` at the
workspace root holds the rest: the [options](#options) that depend on the proofs, and those that need an
audit.

```toml
version = "0.40.0"              # the version of cargo lawful (cargo lawful --version)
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

Every opaque function on the path of a trait law needs an include or an assumption. Include by
default: an include is a proof obligation, an assumption is something to audit, and fewer
assumptions is better. An include brings in the body with everything it calls, often more opaque
functions that need the same choice, and a trait law that depends on what a function computes,
such as the bounds of a header that a decoder returns, needs the include anyway, perhaps with a
[contract](proving.md#contracts) on it. Assume only what does not extract, and prefer an
assumption about code of a lower [tier](trust.md#tiers): one about the standard library to one
about a dependency, and one about a dependency to one about the workspace's own code.
[`cargo lawful reduce`](audit.md#reduce) tries each assumption of a workspace, and says which
the extraction does without and what that leaves opaque.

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
