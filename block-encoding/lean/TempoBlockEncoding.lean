import CommonwareVerification.Check
import TempoBlockEncoding.Gen.Funs
import TempoBlockEncoding.Holds

/-! # What is proved

The laws of the Rust trait `LawfulBlock`
(`crates/consensus/src/consensus/block/formal/lawful.rs`) return `true` on every input for
`impl LawfulBlock for Block` (`formal/claims.rs`), and so does the claim of `formal/claims.rs`
that relates `Write` to the encoding. The laws are the provided methods of the trait, stated on
`Block`'s own `Read`, `Write` and `PartialEq`; the implementation supplies the required
methods and overrides no law. Aeneas extracts the laws and the claims from the production crate
together with what they run: `Block::read_cfg`, the constructor it calls and `Write for Block`
(`crates/consensus/src/consensus/block.rs`), the cache `EncodedBlock`, alloy-rlp's header
decoding and reth's `SealedOrRecoveredBlock`. The execution block codec, the header's timestamp,
the validation of the execution block and the error conversions are not extracted: they are the
fields of the structure `Externals`, and the laws and the claims hold for every value of it whose
functions return. `#check_lawful` and `#check_claims` (`CommonwareVerification/Check.lean` in
`verification/lean`, independent of this code) fail unless every implementation of a lawful trait
leaves each law at the trait's default, and each law and each claim has a proof of exactly that,
using only Lean's standard axioms. The proofs they check need no review.
-/

/--
info: checked the laws of
tempo_consensus.consensus.block.Block.Insts.Tempo_consensusConsensusBlockFormalLawfulLawfulBlockEncodingRule
  [claim_round_trip, claim_canonical_encoding]
-/
#guard_msgs in
#check_lawful tempo_consensus

/--
info: checked the claims [write_is_encoding]
of tempo_consensus.consensus.block.formal.claims
-/
#guard_msgs in
#check_claims tempo_consensus.consensus.block.formal.claims
