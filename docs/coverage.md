# Coverage, audit and linters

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
cargo lawful audit -p my-crate --format pdf -o audit.pdf   # a PDF, typeset with Typst
cargo lawful audit --law my_law                  # report one law
```

The PDF needs [Typst](https://github.com/typst/typst) on `PATH`; its template is `audit/report.typ`,
which reads the JSON report. In the lists of what a law reaches, a function is named by its name, a
type as `type T`, and a trait implementation as `impl Trait for T`.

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
  the top of [`lint/layout.py`](../lint/layout.py). It needs no configuration.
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
