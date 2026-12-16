import CommonwareVerification.Check
import TempoBlockEncoding.Claims

/-! # The theorems that `#check_lawful` and `#check_claims` require

`<law>.holds` for each law of `LawfulBlock`, for `impl LawfulBlock for Block`, and
`<claim>.holds` for each claim of `formal::claims`, from the theorems `<name>_holds` of
`Claims.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file
is not a module.
-/

namespace tempo_consensus.consensus.block.Block.Insts.Tempo_consensusConsensusBlockFormalLawfulLawfulBlockEncodingRule

open tempo_consensus.proofs.claims

theorem claim_round_trip.holds :
    lawful% tempo_consensus.consensus.block.Block.Insts.Tempo_consensusConsensusBlockFormalLawfulLawfulBlockEncodingRule claim_round_trip :=
  round_trip_holds

theorem claim_canonical_encoding.holds :
    lawful% tempo_consensus.consensus.block.Block.Insts.Tempo_consensusConsensusBlockFormalLawfulLawfulBlockEncodingRule claim_canonical_encoding :=
  canonical_encoding_holds

end tempo_consensus.consensus.block.Block.Insts.Tempo_consensusConsensusBlockFormalLawfulLawfulBlockEncodingRule

namespace tempo_consensus.consensus.block.formal.claims

open tempo_consensus.proofs.claims

theorem write_is_encoding.holds : claim% write_is_encoding := write_is_encoding_holds

end tempo_consensus.consensus.block.formal.claims
