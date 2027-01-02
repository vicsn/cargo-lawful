# Writing the proofs

## Automation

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
closes. On the hand-written proof of a block encoding, without hints, it closed 22 of the 75
lemmas and 77 of the 101 `have` steps, where aesop alone closed 11 lemmas. Use it on each lemma and
`have` before writing a proof by hand.

## Contracts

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

A contract is a proof obligation, not an assumption ([What Lean checks](trust.md#what-lean-checks)).
`extract` writes `Contracts.lean` with the theorem of every contract (or adds those it lacks),
tries `lawful_auto` on
them again and again while it closes more, and after each writes
`@[step] theorem <contract>.spec : contract_spec% <contract>`: the contract as a step spec of the
function it calls first, `f xs ⦃ r => k r = ok true ⦄` with the precondition as a hypothesis,
which `step*` uses in the proofs of the other contracts and of the trait laws.

Multiple preconditions may be chained (`if !p1 { return true; } if !p2 { return true; }`),
and any precondition may be computed by a call, as in `if !is_valid(x) { return true; }`: the
spec then assumes `is_valid x ⦃ v => v = true ⦄`. Pre-call `Clone::clone` snapshots (for
`old`-state postconditions) and setup calls before a target call matching the `contract_<target>`
name are peeled into `m = ok v` hypotheses so `@[step]` attaches directly to the target method.
For `Lawful*` trait method contracts, `impl_contract_spec% inst contract_method` emits the
step spec for an implementation. In generic laws over a `Lawful*` trait, any method governed by
a `contract_<method>` trait law drops its unconditional termination hypothesis and receives the
preconditioned `contract_<method>` law instead; `contract_spec_of` can instantiate a `@[step]`
spec from that local hypothesis as well as from a global theorem. `LawfulSpec.Conformance.step`
and `LawfulSpec.Refines` bridge `audit --spec` functional contracts into modular `@[step]` specs
and behavioral refinement proofs.

**Limitations of Rust-level method contracts:** Because contracts are plain executable Rust
functions returning `bool` (written directly with `if !pre { return true; }` guards or expanded
by an attribute macro), they do not support Rust-level quantifiers (`∀`/`∃`), ghost state, or
inline signature attachment on production functions (unlike Verus or Creusot). Quantified
properties (existence, unambiguity, behavioral refinement) are stated and proved in Lean via
`LawfulCheck.Spec`.

## Loops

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

## Writing the proofs with an AI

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
