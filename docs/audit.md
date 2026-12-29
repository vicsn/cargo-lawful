# Audit and linters

## Audit

After `check` or `track-laws` and `extract`, run `cargo lawful audit` to export a report of the
trusted code and assumptions each law (and each `Lawful*` trait implementation) depends on:

```sh
cargo lawful audit -p my-crate                   # Markdown report on stdout
cargo lawful audit -p my-crate -o audit.md       # write Markdown to a file
cargo lawful audit -p my-crate --format json     # machine-readable JSON (or --json)
cargo lawful audit -p my-crate --format pdf -o audit.pdf   # a PDF, typeset with Typst
cargo lawful audit --law my_law                  # report one law
cargo lawful audit -p my-crate --reverse         # the public functions that reach what the laws cover
```

The PDF needs [Typst](https://github.com/typst/typst) on `PATH`; its template is `audit/report.typ`,
which reads the JSON report. In the lists of what a law reaches, a function is named by its name, a
type as `type T`, and a trait implementation as `impl Trait for T`.

The report requires a current extraction, notes whether the proofs are current, and lists what
follows. It measures which functions a law reaches. It checks nothing and fails on nothing: a law
without a link to production is a row of the report that says so. The traces and the links live
under `target/lawful/audit`, where `cargo lawful impact` reads them.

* **Shared trusted base:** workspace revision, `cargo-lawful` version, Charon/Aeneas `release`,
  pinned third-party Rust `[[models]]` (and `lean-models`), and the `[lint.diff]` baseline.
* **What each law reaches**, one entry per law:
  * its [link to production](#link-to-production), and any `Assumed*` trait laws in its signature;
  * the `lawful/` files and functions, grouped by role (`statement`, `attacker`, `model`,
    `harness`, `extract`, `other`);
  * the functions of third-party crate models, by crate and file;
  * the Aeneas `-abstract-externals` that it references, matched back to `lawful.toml` and its
    `# Assumption` comments;
  * the `--opaque` types that it reaches (assumed to have pure, non-panicking drops), tagged as
    explicit (`lawful.toml`), auto-derived (`derived.json`), or external.

  A first entry, **Every law**, holds what does not depend on the law, once: the types whose
  `Drop` implementation `drops.py` verified (`-assume-pure-drop`), any `LazyLock` / `OnceLock`
  statics in the extraction, and the package/part-level options of `lawful.toml`
  (`silence-tracing = true`, `--inline`, `--inline-mut`, stdlib `--include`, and any
  unclassified options).

The JSON report holds the same per law, and for the crate in `summary`.

### Link to production

The report says how each law is linked to the public library functions of production, which
rustdoc supplies. The link has these parts, each only if it applies:

| Part | Meaning |
| --- | --- |
| `calls F` | The law runs production's `F`. |
| `F proved (C)` | The law runs a model of `F`, and the refinement law `C` proves that production's `F` does what the model does. The law holds for production as far as the instances it runs the model on stand for production's. |
| `M MODEL ONLY` | The law runs the model function `M`, which no law links to production. What the law says is not proved of production, whether a test compares the two or not. |
| `no proved link (...)` | The law has neither of the first two parts, for the reason in `coverage.exceptions`. |

A law with neither of the first two parts and no reason has no link: the report shows none. The
table `[coverage]` of `lawful.toml` names the models and the reasons. All its keys are optional.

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
function as the report displays it, such as `<Type as Trait>::method`. A refinement counts only if
its law reaches both functions. Other laws in that module reaching the model function then receive
credit for the public function through that refinement. A model function that neither the
refinements nor `unlinked` name is not shown as a model: the report can not see that a file holds
one, so a reviewer has to check that.

### Reverse

`cargo lawful audit --reverse` reports instead which public functions of each package can reach
what the laws cover. It uses cargo-dylint and the toolchain in `audit/callgraph/rust-toolchain`.
Trait dispatch is an upper bound. Use `--only src/path/` to restrict the report to a source
prefix.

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
