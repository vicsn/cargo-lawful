module

public import CommonwareModels.Bytes

/-! # Models of the `alloy-primitives` crate

Trusted. `alloy-primitives` (`src/bytes_/mod.rs`): `Bytes` is `struct Bytes(pub bytes::Bytes)`,
which Aeneas extracts as the type it wraps. The conversions below have no body to extract.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace CommonwareModels

/-- `impl From<bytes::Bytes> for alloy_primitives::Bytes`: wraps the buffer. -/
@[rust_fun "alloy_primitives::bytes_::{core::convert::From<alloy_primitives::bytes_::Bytes, bytes::bytes::Bytes>}::from"]
def AlloyBytes.from (b : Bytes) : Result Bytes := ok b

/-- `impl Deref<Target = bytes::Bytes> for alloy_primitives::Bytes`: the buffer it wraps. -/
@[rust_fun "alloy_primitives::bytes_::{core::ops::deref::Deref<alloy_primitives::bytes_::Bytes, bytes::bytes::Bytes>}::deref"]
def AlloyBytes.deref (b : Bytes) : Result Bytes := ok b

end CommonwareModels
