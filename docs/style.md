# Style of lawful modules

The rules that hold for every workspace: how a lawful module is laid out, how its laws, their doc
comments and their proofs are written. `cargo lawful lint layout` and `cargo lawful coverage` check the
rules that say so; the rest are for review. A workspace adds what is its own (its shared models,
its recipes, its examples) in a style file beside its lawful modules.

What a proof means, and what is trusted, is in the README: [What Lean checks](../README.md#what-lean-checks)
and [What is trusted](../README.md#what-is-trusted). In short, a proved law returns `true` on every
input, for every implementation of its traits whose functions return, so the theorem also says
that the law terminates.

## Layout of a lawful module

Aeneas names every extracted function after its module path (`lawful.environment.model.symbolic.commit`), so a
lawful module's files are also how the proofs name what they prove. Every lawful module follows
the same rules, which `cargo lawful lint layout` checks:

1. `lawful.rs` sits beside the code under proof and declares the files of `lawful/`.
2. The files of `lawful/` are named for their role:

   | File | Holds | Review |
   | --- | --- | --- |
   | `laws.rs` (required) | The laws, and nothing else: each is `fn law(env: &E, input: &inputs::Law) -> bool`, or `fn law(input: &inputs::Law) -> bool` when it runs on no trait. | All of it. |
   | `laws/inputs.rs` | One struct per law, named for it, holding everything the law quantifies over except its environment. Fields are owned, and the struct derives `Arbitrary` under `cfg_attr(feature = "arbitrary", ...)`, so the fuzzer drives the law through the same entry point. | All of it. |
   | `laws/terms.rs` | What the laws are stated in, such as what a collision is. | All of it. |
   | `laws/attacker.rs` | What the adversary controls: forged proofs and messages, what it derives, how it schedules. | All of it: it bounds what is quantified over. |
   | `environment.rs` | Declares `environment/`: what the laws run on. | |
   | `environment/model.rs` | What the laws run on or compare with that production does not compute: symbolic instances, honest structures, reference definitions. | All of it: these are the assumptions. |
   | `environment/harness.rs` | Plumbing that runs production's code for the laws, adding no assumption. | Little. |
   | Other files of `environment/` | A model of production's code (`rules.rs`, `proof.rs`), or runs of production's public API (`production.rs`, `codec.rs`). | A model that laws are stated over: all of it. |
   | `environment/extract.rs` | Searches that find what a law reports, such as a collision, which the law checks. | None. |
   | `fuzz.rs` | Glue that runs the laws under a fuzzer: an `Arbitrary` `Law` enum with one variant per input, `check`, production's environments, and comparisons with production. | As tests. |
   | `tests.rs` | Tests that run the laws on production. | As tests. |

   The input structs live in `laws/inputs.rs`, not `laws.rs`, because `#check_laws` rejects any constant of the laws namespace that is
   not a law. The environment is a separate argument, not a field of the input, because
   `#check_laws` grants its hypotheses only for the function fields of an argument
   and of the trait implementations it requires,
   and because a fuzzer runs a law on a fixed production environment. A lawful
   module with only an `environment`, such as a model that several modules share, needs no `laws.rs`.

3. A file that outgrows itself becomes a directory of the same name beside it, whose files are
   named for what they hold: `environment/model.rs` declares `model/symbolic.rs` and
   `model/trace.rs`, never `model_trace.rs`.
4. Every file is declared by its parent as `#[path = "<parent>/<name>.rs"] mod <name>;`, so its
   name is its module's name.
5. Names are snake_case.
6. A lawful module compiles with `cfg(lawful)`, which cargo lawful sets, and no feature: the
   `#[cfg]` of `mod lawful;` (or of a macro around it) and of an import from a
   lawful module, other than its fuzz glue, names `lawful`. Features such as `fuzz` also compile
   `Arbitrary` derives, which Aeneas cannot translate.
7. A lawful module with laws has `#![cfg_attr(lawful, allow(dead_code))]`: cargo lawful compiles
   it for the laws alone, without the tests and the fuzzer that call the rest.
8. In `lawful.toml`, a comment that says "Assumption" states what a package's
   `-abstract-externals` and `--inline` assume. A `part` of a package extracts some of its laws apart
   from the others, with options of its own.

## Laws

1. A law states a property of production, and runs production's function, never a copy of it.
   `model.rs` holds only what production does not compute (an honest structure, a symbolic
   instance, an attacker). Where a law runs a model of production's code instead, its doc comment
   says so. Another law proves that production does what the model does, or the doc comment says
   `TESTED ONLY`.
2. A law holds for every implementation of its traits whose functions return on every input, which
   is all that `#check_laws` assumes. If production's implementation panics outside its documented
   domain, the law is instead stated over a trait `Assumed*` of `environment/model`, whose provided
   methods say on which inputs its functions return, and other laws prove those methods of
   production's implementations. Where an assumption such as "the hash has no collisions" would be
   needed, the law returns `true` on a counterexample that `laws::terms` checks (two terms
   that collide), instead of assuming it away.
3. A law with a hypothesis checks it first and returns `true` when it fails:
   `if !hypothesis { return true; }`, then the conclusion. Each check is a named function of
   `terms` or `harness`, so the law reads as its English statement.
4. A property about what production does not do on a path ("draws its secret only after the
   signature verifies") is stated by running production with an argument that panics when it is
   used. Aeneas extracts a panic as failure, so the law returns
   `true` only if that path never reaches it.
5. A law function contains no loop: Aeneas extracts a loop as a function of its own, which
   `#check_laws` would count as a law. Loops go in `terms` or `harness`.
6. Types the laws extract derive `Debug`, `PartialEq` or `Eq` only through
   `#[cfg_attr(test, derive(...))]`, so their extraction does not pull in the formatting
   machinery.
7. A law's name is snake_case and says what it guarantees (`listen_draws_after_verifying`,
   `decode_rejects_duplicates`), not a number or a technique.
8. Every law runs on production in a test (`lawful/tests.rs`) or a fuzz target
   (`lawful/fuzz.rs`), so a law that is false on production fails a test before it fails a proof.
9. Every law calls a public library function of production, so that it is about code that
   production's users run. A law's *production frontier* is what the law and its plumbing
   reach first outside the lawful modules: the walk starts at the law, goes through every
   function of `lawful.rs` and `lawful/` except the assumptions, so through the statement
   (`laws.rs`, `laws/`: laws, terms, inputs) and the plumbing (`environment/harness`,
   `environment/extract` and any other lawful file), and stops at the first function defined
   anywhere else. It neither enters nor counts a function of the assumptions, the attacker
   (`laws/attacker.rs`, `laws/attacker/`) and the model (`environment/model` and a
   model that modules share), the same roles as in the doc comments' last line
   (below): a public function that only the model calls is part of what the model assumes, not
   of what the law runs on production. Passing a trait implementation to a function does not
   call its methods. A
   *public library function* is a function, method or trait method that
   the users of its crate can call: one that the crate's rustdoc JSON (default features) documents, so reachable through public paths from the crate root, re-exports
   included and `#[doc(hidden)]` items excluded. A method of a trait implementation also counts
   when rustdoc documents its type and its trait (or the trait is of another crate), because
   rustdoc leaves out the implementations of a type that only a public type alias names.
   `Drop::drop` never counts. A law that neither calls one nor runs a model proved to match one
   explains why in its generated doc comment. The reason lives in `coverage.exceptions` of
   `lawful.toml`.
   `cargo lawful coverage` prints how each law is
   linked to production, and fails on an unlisted law without such a link, and on a listed law that has one, no longer exists, or
   whose doc comment gives another reason.

## Doc comments of laws

A law's doc comment has the form

```text
/// **Title.** Statement, in terms of the arguments, with every exception named. Why the
/// statement matters and why it is not trivial.
/// Link to production: ...
/// Depends P% on lawful code (statement S%, assumptions A%, plumbing H%) of N lines.
```

- The title is a short sentence in the present tense stating the property. Properties are not
  numbered, here or in a README: a number goes stale as soon as a law is merged or removed. A
  law is referred to by its name.
- The statement names the arguments in backticks and gives every way out the law allows
  ("unless the listener's identity key leaked earlier", "or the two shards collide"). A
  reader must be able to tell from it alone when the law says nothing.
- The last sentences say why the law is worth proving: which attack, misuse or wrong result it
  rules out, or which caller or other law relies on it; and why it does not hold for a trivial
  reason (its hypothesis is satisfiable by an honest run, a weaker implementation would break it,
  or it pins down a value rather than its type). A law that cannot say this is merged into its
  neighbour or removed.
- The last line says how much of what the law runs an auditor must read rather than Lean
  proves about production: of the source lines of the law and of every extracted function it
  reaches, the share in lawful modules (`lawful.rs` and `lawful/`), against production elsewhere
  in the repository. It splits that share by the role of each file in the layout above:
  the statement (`laws.rs` and the rest of `laws/`), the assumptions
  (`laws/attacker.rs`, `environment/model` and a model that modules share) and plumbing
  (`environment/harness`, `environment/extract` and any other file of the module, including a model
  such as `environment/rules.rs`), each a share of all `N` lines. Lines of
  Rust's core library count as neither, and the trait implementations a law is given are not
  reached. `cargo lawful coverage --write` writes this line and `--check` fails if
  it is stale. A law about a model depends 100% on lawful code, whether or not the model is linked to
  production: the line before says that.
- The line before it says how the law is linked to the public library functions of production.
  `cargo lawful coverage` writes and checks it too. It has these parts, each only if it applies:

  | Part | Meaning |
  | --- | --- |
  | `calls F` | The law runs production's `F`. |
  | `F proved (C)` | The law runs a model of `F`, and the refinement law `C` proves that production's `F` does what the model does. The law holds for production as far as the instances it runs the model on stand for production's. |
  | `F TESTED ONLY` | The law runs a model of `F` that no law links to production: only tests or fuzzing compare the two. What the law says about `F` is not proved of production. |
  | `M MODEL ONLY` | The law runs the model function `M`, which stands for no public function. |
  | `no proved link (...)` | The law has neither of the first two parts, for the reason in `coverage.exceptions`. |

  The proved links come from `coverage.refinements` of `lawful.toml`, and coverage checks each
  against the extraction. The other two come from `coverage.models`, which also names
  the helpers in the files of the models. Coverage fails if a law runs a function of such a file that
  is in neither list. It can not see whether a test compares a model with production, nor that a file
  which neither list names holds a model: a reviewer has to check both.

## Lean

1. Every Lean file other than `Gen/` opens with a `/-! # Title` docstring that says what it
   proves ("Proves `law` of `path/to/laws.rs`.") or what it states about which
   production function, and ends with "Checked; nothing here is trusted." A trusted file says
   that it is trusted and why it must be.
2. Each law `c` has one theorem `c_true`, stating that `c` returns `ok true`, in the
   proof file named for its property; `Holds.lean` derives `c.holds` from it and nothing else.
3. `Gen/` is never edited by hand or committed: cargo lawful writes it to the Cargo target
   directory on every check.
4. No `sorry`, no `axiom`, and no dependence on axioms beyond `propext`, `Classical.choice`
   and `Quot.sound` (cargo lawful and `#check_laws` check this).
5. Prove what each production step returns as an equation or spec, then assemble the law from
   those, rather than unfolding a whole run in one proof.
6. Helper lemma names cannot collide once the root module imports every file of a package: give a file's specs
   their own namespace or a name specific to the file.
7. `set_option` stays at the top of the file that needs it, never in a shared file.

## READMEs

A target's README says in one sentence what is proved, and in one sentence what each file of the
lawful module is for. What a law guarantees, assumes and leaves out is in its doc comment.

## Prose

These apply to READMEs, doc comments and Lean docstrings alike.

- State what is true now, in the present tense. Do not narrate history ("previously", "now
  also") or hedge ("should", "we believe").
- Write for an auditor who knows the production code and not the proofs. Say *production* for
  the code that ships, *law* for a Rust function that returns `true`, *model* for what the
  laws assume, *harness* for plumbing, and *trusted* only for the trusted base (see the README).
- Every sentence that says something is guaranteed names the law or theorem that guarantees it.
- Name code in backticks and link files relatively. Use plain ASCII in Rust comments and in
  Markdown outside code; Lean code may use Unicode.
- Prefer short words and short sentences; one idea per sentence.
