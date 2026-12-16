# cargo lawful

A standalone Cargo subcommand for the private Commonware Block implementation in
Tempo's default-feature consensus library. Add the cargo-lawful checkout to PATH, then run the commands in a Tempo Git checkout.

```sh
chmod +x cargo-lawful
export PATH="$PWD:$PATH"
cd /path/to/tempo
cargo lawful track-claims -p tempo-consensus
# Inspect or edit the Rust file named by "binding".
cargo lawful witness
cargo lawful extract
# Inspect or edit the Lean files in "proof_directory".
cargo lawful prove
cargo lawful status
cargo lawful check
```

Each command accepts `--output-dir PATH` for a dedicated empty or previously
initialized directory. The default is Cargo's target directory plus `lawful/`.
Stdout contains JSON on success. Diagnostics go to stderr. Copy `impls/` and
`proofs/` elsewhere before cleaning the target directory.

## Requirements

Use Python 3.10+ on Unix, Git, Tempo's Rust build prerequisites, and elan with
the version in `block-encoding/lean/lean-toolchain`. Discovery uses private
rustdoc JSON (tested on Rust 1.100.1 with RUSTC_BOOTSTRAP scoped to
tempo_consensus for that invocation). Lake fetches the pinned Aeneas library.

Extraction needs the local `tempo-block-encoding` builds of
[vicsn/charon](https://github.com/vicsn/charon/tree/tempo-block-encoding) and
[vicsn/aeneas](https://github.com/vicsn/aeneas/tree/tempo-block-encoding).
Set CHARON and AENEAS to their absolute executable paths or put both binaries
under `~/.cache/hax/tools/aeneas/build-20db1d0-tempo-block-encoding.local/`.
Discovery and the native witness can run independently of extraction and Lean.

## What is checked

* `track-claims` resolves the trait and self type from compiler paths and records
  the implementation span, decoder configuration and laws in manifest.json.
  The single supported profile requires exactly one local Block implementation
  at the expected Tempo path. Additional implementations or unknown configurations
  cause an error. Each configuration has its own editable Rust binding.
* `witness` removes the RLP string header of an EIP-1559 transaction and checks
  the two encodings through production decoding. On stock Tempo
  `ca36672508`, expect a nonzero exit with **counterexample to claim_canonical_encoding**.
  On `vicsn/tempo` revision `0a7227b3a8`, expect one passing test and a successful
  `check`. A compiler failure establishes neither result.
* `extract` builds a temporary copy of the checkout from tracked and nonignored
  untracked regular files. It attaches a private child module, replacing any
  bundled block formal files in the copy. Charon extracts the library without
  enabling a formal feature. Aeneas writes fresh Lean definitions to Gen/.
  The fixed profile starts with checked proofs. The unit profile starts with
  open goals for the stock instance. Reruns preserve edits.
* `prove` checks source, bundle, binding and extraction fingerprints, assembles
  the Lake project and runs the checker. `status` also compares proof fingerprints.
  `check` rediscovers, runs the witness, extracts and proves in order, stopping
  on the first failure. Run `extract` separately to inspect a failing decoder.

Review the configuration rule and the hash collision exception in the binding.
The JSON field `custom_binding` flags deviations from the bundled template.
A successful proof is relative to that binding. Stock uses the unconditional
rule for (). The fixed rule follows the production activation timestamp.
The two `claim_*` methods require exact round trips and unique encoding of equal
in-scope blocks up to a block hash collision. A separate `write_is_encoding`
claim relates cached bytes to fresh RLP encoding for in-scope blocks.

The guarded Lean roster requires both default methods on the discovered Block
and the additional cache claim. The trusted base includes the compiler,
extraction tools, Lean, the checker and the models. Abstracted functions in
`block-encoding/aeneas.args` are assumed to return. This covers contiguous inputs
and leaves validation of a block's timestamp against its parent to consensus.

The specification, witness, models and proof scripts adapt
[Tempo's block verification](https://github.com/vicsn/tempo/tree/0a7227b3a8fba496b4ab6fe5b11062e147f61be1/verification)
under [Tempo's MIT license](LICENSE-TEMPO).
