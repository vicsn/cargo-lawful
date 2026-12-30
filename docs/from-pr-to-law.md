# From a pull request to a law

How to choose what to prove about a change, how to tell that the proof says something, and what to
report. The commands are those of [Commands](commands.md#from-a-change-to-a-law). How a lawful
module is laid out and how laws, their doc comments and their proofs are written is in the
[style](style.md); a workspace that has lawful modules may add its own beside them.

## 0. Set up

- Run `sh install.sh <release>` of cargo lawful, with the release that `lawful.toml` names
  ([Requirements](install.md)). Put the directory of the proofs where `artifacts` of
  `lawful.toml` says.
- Work on the branch that holds the lawful modules, with the pull request applied as one local
  commit: the diff from its merge base with the target branch to its head, and nothing else of the
  target branch. `cargo lawful lint diff --pr <commit>` then checks that production is the baseline
  plus that commit.
- Change `lawful.toml`, lawful modules, the proofs, and one line per crate that declares the module
  (`#[cfg(any(test, lawful))] mod lawful;`). Change no other production code, and do not prove a copy
  of it: a proof about a copy says nothing of what ships.
- Use no `sorry`, no `axiom`, and neither `native_decide` nor `bv_decide`, whose axiom the check
  rejects.
- Keep notes as you go: the table of step 1, each command with its verdict and the time, and what
  you gave up on and why. The report is written from them.
- If time is limited, stop proving while enough is left for step 6, and run its checks for the
  packages you touched (`-p <package>`) instead of the whole workspace. Say so in the report.

## 1. List what changed

```sh
cargo lawful impact <base>            # or <base>..<head>
```

Read every function it lists, not only the ones that already have laws. For each changed
behaviour write one row before proving anything:

| Function | What goes wrong if it is wrong | Candidate law, in one sentence | Kind | Extracts? | Status |
| --- | --- | --- | --- | --- | --- |

Rank the rows by the second column. The row that is cheapest to prove is rarely the one that matters
most, and a report that proves one row must still show the others. Functions that only pass values
on to a row above may share one row. A function with several properties (it returns, its count, its
members) gets a status for each.

## 2. Choose the kind of law

| Kind | States | Use it when |
| --- | --- | --- |
| Law on production | A property of what a public function returns, by calling it. | The function extracts. This is the default. |
| Refinement | Production's function and a model of it return the same on every input. | Other laws are easier to state on the model. They then hold of production through this one. |
| Law on a model | A property of the model alone. | The function does not extract. Say that no law links the model to production: the law is not about production then. |
| Contract (`contract_*`) | What one function returns, as a step that other proofs reuse. | Several laws call the same function and need the same fact. |
| Trait law (`Lawful*` trait) | A property that every implementation of a trait must have. | The change adds or alters an implementation of a trait with trait laws. |
| Assumed trait (`Assumed*`) | What a law takes for granted of a type parameter. | The law holds only where the parameter behaves, and other laws prove that production's types do. |

A change that touches a function under **Reached by laws** has usually broken a refinement or
made a law say too little. Repair those first: every law that relies on the refinement is
unproved until it holds again.

A law on a private function is linked to no public function. Give it an entry in
`coverage.exceptions` of `lawful.toml`, with the reason why no public function reaches it through
extracted code: `cargo lawful audit` shows the reason as the law's link to production.

## 3. See whether it extracts

```sh
cargo lawful probe <file>:<line>
```

Run it for each candidate instead of guessing. If the function does not extract, the report names
the reason. Then, in order of preference:

1. State the law on a synchronous function that it calls and that holds the logic.
2. Follow the hint, or add an option that assumes nothing (`--include`, `--opaque` of a function).
   A crate without a table `[package.<name>]` in `lawful.toml` gets one.
3. Write a model, with a refinement law that proves it to match production. Without that law,
   what is proved is about the model only.

Do not change production to make it extract.

## 4. Make sure the law says something

A law that Lean proves can still be empty. Before the proof, check each of these:

- **It fails on the old code.** Run the law as a test on the revision before the change. If it
  passes there too, it does not capture the change. A change that preserves behaviour, such as an
  optimization, has no such law: say so in the report, run each law as a test on the old code
  where its function exists, and state the laws as what the new code must keep, not as what
  catches the change.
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

Every function of `lawful::laws` must be proved, or the check of the package fails. A candidate
that is not proved does not stay in `laws.rs`: keep it as a test in `lawful/tests.rs`, or drop it.

Add no assumption to get a proof through: include the function and prove through it. Where an
assumption is needed (`-abstract-externals`, a model of a dependency, `--opaque` of a type),
because the function does not extract, write beside it what it assumes and why that holds, and
list it in the report.

## 6. Finish

```sh
cargo lawful check
cargo lawful audit           # read how each law is linked to production
cargo lawful reduce -p <package>   # take the dead, redundant and positive options
cargo lawful lint            # with diff --pr <commit> on a branch that holds the pull request
```

Report the table of step 1 with its last column filled, each status with its reason:

- **proved**: a law that `cargo lawful check` lists as `Proved` and that calls the production function
  of the row. Name the law.
- **proved on a model**: the law runs a model of the function. Name the refinement law that proves
  the model to match production. Without one, the row is not proved.
- **not proved**: say what was tried, and why it stopped. A test that passes does not change the
  status.

A Lean theorem that no law uses is none of these: only what `cargo lawful check` lists counts.
Describe the rows that are not proved from the code, not from memory of the diff. List the
assumptions and the options you added, and the checks you did not run.
