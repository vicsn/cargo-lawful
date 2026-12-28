# From a pull request to a law

How to choose what to prove about a change, and how to tell that the proof says something. The
commands are those of the [README](../README.md#from-a-change-to-a-law).

## 1. List what changed

```sh
cargo lawful impact <base>            # or <base>..<head>
```

Read every function it lists, not only the ones that already have laws. For each changed
behaviour write one row before proving anything:

| Function | What goes wrong if it is wrong | Candidate law, in one sentence | Kind | Extracts? | Status |
| --- | --- | --- | --- | --- | --- |

Rank the rows by the second column. The row that is cheapest to prove is rarely the one that matters
most, and a report that proves one row must still show the others.

## 2. Choose the kind of law

| Kind | States | Use it when |
| --- | --- | --- |
| Law on production | A property of what a public function returns, by calling it. | The function extracts. This is the default. |
| Refinement | Production's function and a model of it return the same on every input. | Other laws are easier to state on the model. They then hold of production through this one. |
| Law on a model | A property of the model alone. | The function does not extract. Say that only a test links the model to production, and write that test. |
| Contract (`contract_*`) | What one function returns, as a step that other proofs reuse. | Several laws call the same function and need the same fact. |
| Trait law (`Lawful*` trait) | A property that every implementation of a trait must have. | The change adds or alters an implementation of a trait with trait laws. |
| Assumed trait (`Assumed*`) | What a law takes for granted of a type parameter. | The law holds only where the parameter behaves, and other laws prove that production's types do. |

A change that touches a function under **Reached by laws** has usually broken a refinement or
made a law say too little. Repair those first: every law that relies on the refinement is
unproved until it holds again.

## 3. See whether it extracts

```sh
cargo lawful probe <file>:<line>
```

Run it for each candidate instead of guessing. If the function does not extract, the report names
the reason. Then, in order of preference:

1. State the law on a synchronous function that it calls and that holds the logic.
2. Follow the hint, or add an option that assumes nothing (`--include`, `--opaque`).
3. Write a model, with a refinement law or a test that compares it with production.

Do not change production to make it extract, and do not prove a copy of its code: a proof about a
copy says nothing of what ships.

## 4. Make sure the law says something

A law that Lean proves can still be empty. Before the proof, check each of these:

- **It fails on the old code.** Run the law as a test on the revision before the change. If it
  passes there too, it does not capture the change.
- **Its hypothesis can hold.** A law that returns `true` early on every input, or on every input
  that an honest caller produces, proves nothing. Show one input that reaches the conclusion.
- **It is not the function restated.** `f(x) == <the body of f>` only proves that `f` returns. State
  what a caller relies on: a bound, an agreement between two functions, a rejection.
- **Its model can disagree.** If the model answers the same on every input, such as a check that
  always accepts, laws over it are vacuous.
- **Every exception is named.** The doc comment lists each case in which the law says nothing.

## 5. Prove it

```sh
cargo lawful check --law <name>          # extract and prove the part that holds it
cargo lawful prove -p <package> --module <File>   # iterate on one proof file; checks no law
```

Add no assumption to get a proof through. Where one is needed (`-abstract-externals`, a model of a
dependency), write beside it what it assumes and why that holds, and list it in the report.

## 6. Finish

```sh
cargo lawful check
cargo lawful coverage --check
cargo lawful lint            # with diff --pr <rev> on a branch that holds the pull request
```

Report the table of step 1 with its last column filled: **proved** (on production, or through which
refinement), **tested only**, or **not attempted**, each with the reason. Describe the rows that are
not proved from the code, not from memory of the diff.
