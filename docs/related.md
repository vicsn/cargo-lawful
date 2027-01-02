# Related tools and future work

## Rust verification tools

✅ means the linked workflow documents the feature. ❌ means the workflow omits it or
the documentation does not establish support. The experimental row shows design goals.

| Tool | Backend | Method specs | Custom laws | Native laws | Law checks | Impl discovery | Program extraction | Coverage support |
| --- | --- | :---: | :---: | :---: | :---: | :---: | :---: | --- |
| **cargo-lawful** | Lean 4 | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | Audit report (production links, trusted share) + opt-in `audit --spec` (5-check Lean spec verification) |
| [Djinn][djinn] | SMT (Z3) / Lean | ✅ | ✅ | ❌ | ✅ | ❌ | ❌ | Specification-completeness checks (vacuity, domain coverage, existence, unambiguity) |
| [Creusot][creusot] | Why3 | ✅ | ✅ | ❌ | ✅ | ❌ | ❌ | None built in |
| [Verus][verus] | Z3 | ✅ | ✅ | ❌ | ✅ | ❌ | ❌ | Spec/exec separation; no built-in spec completeness |
| Verus + Charon/Aeneas (experimental proposal) | Z3, Lean 4 | ✅ | ✅ | ❌ | ✅ | ❌ | ✅ | Planned spec/body alignment |
| [TraitInv][traitinv] | Kani | ❌ | ❌ | ❌ | ✅ | ❌ | ❌ | Kani reachability / cover checks (bounded) |
| [Prusti][prusti] | Viper / SMT | ✅ | ❌ | ❌ | ❌ | ❌ | ❌ | None built in |
| [Flux][flux] | SMT | ✅ | ❌ | ❌ | ❌ | ❌ | ❌ | None built in |
| [VeriFast][verifast] | Symbolic execution / SMT | ✅ | ❌ | ❌ | ❌ | ❌ | ❌ | None built in |
| [RefinedRust (2026 extension)][refinedrust] | Rocq / Iris | ✅ | ❌ | ❌ | ❌ | ❌ | ✅ | None built in |
| [hax][hax] | Lean, F*, Rocq and others | ✅ | ❌ | ❌ | ❌ | ❌ | ✅ | None built in |
| [Keal][keal] | Lean 4 | ❌ | ❌ | ❌ | ❌ | ❌ | ✅ | None built in |
| [rocq-of-rust][rocq-of-rust] | Rocq | ❌ | ❌ | ❌ | ❌ | ❌ | ✅ | None built in |

The laws of this table are those of a trait.

- **Method specs** express preconditions, postconditions or refinements on Rust methods.
  cargo-lawful states them without new syntax via naming-convention `contract_*` functions
  (supporting chained preconditions, pre-call `clone`/setup snapshots, and modular `@[step]`
  specs), `Lawful*` trait method contracts (`impl_contract_spec%`), behavioral refinement
  (`LawfulSpec.Refines`), and optional 5-check completeness (`audit --spec`), without
  Rust-level quantifiers (`∀`/`∃`), ghost state, or inline signature attachment.
- **Custom laws** let authors state a property across calls that each implementation
  must prove, such as [toggling twice restores the original value](../tests/aeneas/parent/src/lib.rs).
- **Native laws** let Rust tests run the same law as a predicate.
- **Law checks** generate proof obligations or test harnesses for the trait's laws on a
  given implementation. TraitInv checks predefined trait laws within Kani's bounds.
- **Impl discovery** automatically lists downstream implementations to check. cargo-lawful
  finds explicit, non-blanket `Lawful*` implementations in the selected packages.
- **Program extraction** translates Rust bodies into definitions in Lean or Rocq.

The proposed Verus fork would preserve trait specifications before erasure and prove them
in Lean against Rust bodies extracted by Charon and Aeneas. It would retain Verus's
[assumptions about unverified implementations][verus-external].

[djinn]: https://github.com/djinn-lang/djinn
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
  well, by starting Charon from every implementation of a lawful trait in the translation.
  Rustdoc of the workspace does not show them, so each workspace proves its own implementations.
* Include first: `init` derives an assumption (`-abstract-externals`) for every opaque function
  that a trait law reaches, and [`reduce`](audit.md#reduce) then tells which of them the
  extraction does without. `init` could try each include itself, greedily, and assume only what
  does not extract or what leaves opaque code of the same tier: a workspace would start with the
  assumptions that `reduce` ends with, and with more to prove.
* `reduce` tries one option at a time. Two options that only go together stay; a pass that takes
  each positive option and tries the rest again would find them. The repairs of an extraction
  (`--opaque`, `--hide-traits`) take the first pattern that works, not the narrowest.
* Fewer assumptions: drop from `-abstract-externals` the functions that only calls no input
  reaches make, and assume of each function that it returns on the inputs the trait laws give it
  rather than on every input (a change to `#check_lawful`).
* Invariants and measures computed with arithmetic: `lawful_loop` takes the argument of a marker
  only when it is computed without calls.
