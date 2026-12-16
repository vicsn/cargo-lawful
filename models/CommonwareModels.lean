module

public import CommonwareModels.Core
public import CommonwareModels.Bytes
public import CommonwareModels.Codec
public import CommonwareModels.Alloy
public import CommonwareModels.Tempo

/-! # Models of the items that extracted crates call and Aeneas's library does not model

Trusted: a proof about extracted code holds of the crate only if each model behaves like the item it
models. Each model cites the Rust source it follows. A model of an item whose behavior is undefined
on some inputs (`get_unchecked`, `unwrap_unchecked`, `unreachable_unchecked`) fails on them, so a
proof that the code returns shows that it never reaches them.

`extract.sh` passes the list of these models, `models.json`, to Aeneas, which then calls them
instead of declaring the items opaque. `lake exe extract_json CommonwareModels models.json` writes
the list from the `rust_*` attributes below (`check.sh` of each target that uses it checks that the
committed list is current).
-/
