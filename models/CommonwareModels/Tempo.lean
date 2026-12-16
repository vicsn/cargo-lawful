module

public import Aeneas

/-! # Models of items of the Tempo crates

Trusted. Items of this repository that Aeneas cannot extract, each with the reason.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace CommonwareModels

/-- `tempo_consensus::consensus::block::TOO_MANY_TRANSACTIONS` (`crates/consensus/src/consensus/block.rs`),
the error message `const_str::concat!("more than ", MAX_BLOCK_TRANSACTIONS, " transactions")`.
Aeneas cannot evaluate the compile-time code of `const_str`, and declares an opaque constant as
a computation that may fail. The model is an opaque string instead: it only states that reading
the constant does not fail, which holds because the compiler evaluates a constant, and rejects
the crate if that panics. Nothing is assumed about the text: the empty string below only shows
that the type has a value, and does not define the constant. -/
@[rust_const "tempo_consensus::consensus::block::TOO_MANY_TRANSACTIONS"]
opaque consensus.block.TOO_MANY_TRANSACTIONS : Str := toStr ""

end CommonwareModels
