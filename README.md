# cargo lawful

A Cargo subcommand that finds every implementation of a `Lawful*` trait and every law in a
workspace, extracts the production crate to Lean with Charon and Aeneas, and checks a proof of
every trait law of every implementation and of every law.

- A **law** is a function of a workspace package that returns `bool`, directly in a module whose
  path ends with `lawful::laws`: it returns `true` on every input exactly when its property holds.
- A **lawful trait** is a Rust trait whose name starts with `Lawful`. Its **trait laws** are its
  provided methods that return `bool`: each returns `true` on every input exactly when its property
  holds of the implementing type.

A proved law holds for every input, of the code that ships: the proof is about the extraction of
production, and Lean checks it. [What is trusted](docs/trust.md) says what that rests on.

## Quick start

```sh
git clone https://github.com/vicsn/cargo-lawful && export PATH="$PWD/cargo-lawful:$PATH"
sh cargo-lawful/install.sh <release>                # Charon, Aeneas, their toolchain and elan
cd /path/to/workspace
cargo lawful init --artifacts ../proofs             # writes lawful.toml, once
cargo lawful check --artifacts ../proofs            # the whole workspace
cargo lawful check -p crate --artifacts ../proofs   # only the given packages (repeatable)
```

The directory of the proofs is required: `--artifacts`, or `artifacts` in `lawful.toml`. The proofs
of a package are the Lean library `<artifacts>/<Lib>`, where `<Lib>` is the crate name in
CamelCase; `extract` writes one for a package that has none. What cargo lawful derives goes to
`lawful/` in Cargo's target directory, never to the workspace.

## Commands

| Command | Does |
| --- | --- |
| `init` | Writes `lawful.toml`, derives its assumptions and scaffolds missing implementations. |
| `track-laws` | Records the lawful implementations, the contracts and the laws. |
| `extract` | Translates each package to Lean, deriving the options that repair a failure. |
| `prove` | Builds the proofs against the extraction, and checks every trait law and law. |
| `check` | `track-laws`, `extract` and `prove`. |
| `status` | Says whether the extraction and the proofs are current. |
| `impact` | Lists the production functions that a change touches, and the laws that reach each. |
| `probe` | Tells whether one function extracts, before there is a law about it. |
| `audit` | Exports a report of the trusted code of each crate, and of how each law is linked to production. |
| `reduce` | Tells which options that assume something the extraction does without, and at what cost. |
| `lint` | Checks the layout of lawful modules, and that production is that of a baseline. |

`cargo lawful <command> --help` lists the options of a command.

## Documentation

- [Commands](docs/commands.md): each command, and the two that serve a change, `impact` and `probe`.
- [Configuration](docs/configuration.md): `lawful.toml`, the options and what each assumes, what cargo
  lawful derives, drops, and the models of dependencies.
- [What is trusted, and what is checked](docs/trust.md): the trusted base, and what the Lean checker
  requires of a proof.
- [Writing the proofs](docs/proving.md): `lawful_auto`, contracts, loops, and a prompt for an agent.
- [Audit, reduce and linters](docs/audit.md): the reports about laws, assumptions and code.
- [The style of lawful modules](docs/style.md): the layout of a lawful module, and how laws, their
  doc comments and their proofs are written.
- [From a pull request to a law](docs/from-pr-to-law.md): a guide from a change to what is proved of it.
- [Requirements](docs/install.md): what to install, and where it goes.
- [Related tools and future work](docs/related.md).
- [CONTRIBUTING.md](CONTRIBUTING.md): the code, the tests and a release. [CHANGELOG.md](CHANGELOG.md):
  what each version changed.

## License

This project is dual licensed under the [MIT](LICENSE-MIT) and [Apache 2.0](LICENSE-APACHE)
licenses.
