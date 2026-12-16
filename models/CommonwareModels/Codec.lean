module

public import Aeneas

/-! # Models of the `commonware-codec` crate

Trusted. `commonware-codec` 2026.11.0 (`src/error.rs`): the error of a read.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace CommonwareModels

/-- `commonware_codec::Error`, variant by variant. `Wrapped` keeps its context and drops its
source, a `Box<dyn core::error::Error + Send + Sync>`: Aeneas does not translate trait objects
in type declarations, and nothing extracted reads the source of an error. Extracted code builds
`Wrapped` only in functions that are left abstract (the error closures of `Block::read_cfg`). -/
@[rust_type "commonware_codec::error::Error" (prefixVariantNames := true)]
inductive CodecError where
  | EndOfBuffer
  | ExtraData (n : Usize)
  | InvalidVarint (n : Usize)
  | InvalidUsize
  | InvalidBool
  | InvalidEnum (b : U8)
  | InvalidLength (n : Usize)
  | Invalid (context : Str) (message : Str)
  | Wrapped (context : Str)

end CommonwareModels
