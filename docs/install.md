# Requirements

A Rust toolchain to build `cargo-lawful` (`cargo install --path .` or `cargo build --release`),
Git, the workspace's Rust toolchain, and elan with the Lean version in `lean/lean-toolchain`. The
rest is installed by

```sh
sh install.sh <release>      # the release that lawful.toml names, such as build-adc5eea
```

which fetches Charon and Aeneas of that release of [vicsn/aeneas](https://github.com/vicsn/aeneas)
into `~/.cache/hax/tools/aeneas/<release>/`, the Rust toolchain that `<release>/rust-toolchain` names
with its components, and elan when it is missing. Releases hold builds for Linux: elsewhere build
both from the fork and set `CHARON` and `AENEAS` to their paths. cargo lawful names this command
when a tool is missing.

Discovery uses private rustdoc JSON with `RUSTC_BOOTSTRAP` scoped to the documented crate. The
toolchain of the release needs its components, `miri` among them: Charon reads the standard
library that Miri builds, whose MIR is not optimized. Without it Charon would read rustc's, in which
calls such as `Ordering::is_lt` are inlined, so cargo lawful stops and names the command to run.

Lake fetches the pinned Aeneas library and Mathlib once into `~/.cache/cargo-lawful/lake/`, shared
by every workspace. Only the resolution of the dependencies and their first build write there, one
process at a time under a lock; after that, each output directory keeps its manifest, so builds of
several workspaces at once only read the shared packages. `XDG_CACHE_HOME` moves both caches.
