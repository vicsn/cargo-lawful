# What is trusted, and what is checked

## What is trusted

![The flow of cargo lawful for a dependency that states trait laws and a client that implements them, colored by who audits each input](audit.svg)

Only the colored inputs are trusted:

* **Once, for everyone:** the compiler, Charon, Aeneas, Lean, the statements of the checker
  (`lean/LawfulCheck/Check.lean` and `Prelude.lean`), and the models: Aeneas's library for the
  standard library, and [models of dependencies](configuration.md#models-of-dependencies). Each is pinned, so a
  new pin or a new model needs a new audit.
* **By the library:** its trait laws, and the assumptions of its own implementations. Its clients reuse
  them.
* **By the client:** its implementations (what they override is part of the trait laws' statement) and
  their assumptions.

An *assumption* is what an option of `lawful.toml` takes for granted without a proof. [Options](configuration.md#options)
marks every option that makes one, mostly `-abstract-externals`. Aeneas already models every function as a
function of its arguments.

### Tiers

An assumption weighs by whose code it is about. From the heaviest:

1. **Target code**: the crates of the workspace, which the laws are about.
2. **A dependency**: a crate outside the workspace.
3. **The standard library**: `core`, `alloc` and `std`.

Trading an assumption for one of a lower tier is a gain: assuming that `to_string` returns is
less than assuming that the workspace's own verifier does. The [audit](audit.md#audit) names the tier of each
assumption and counts them, and [`reduce`](audit.md#reduce) judges a change by it.

Everything else needs no review. An item that is neither extracted nor modeled becomes an
`opaque` constant, of which Lean knows only the type: a trait law that needs more of it fails rather than
holds by accident. The extraction, the [contracts](proving.md#contracts) and the proofs are checked by Lean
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
