import TempoBlockEncoding.Read
import CommonwareVerification.Check
import CommonwareVerification.Slice

/-! # The laws and the claims

The laws `claim_round_trip` and `claim_canonical_encoding` of `LawfulBlock` return `true` for
`impl LawfulBlock for Block`, stated with `lawful%`, and so does the claim
`write_is_encoding`, stated with `claim%`: for every behavior
of the functions that are left abstract (the fields of `Externals`), provided they return. From
`decode_full` (`Read.lean`), and because a field of `Externals` is a function: a second call on
the same arguments returns what the first did. Checked; nothing here is trusted. Like
`Check.lean`, which it imports, this file is not a module.
-/

open Aeneas Aeneas.Std Result

set_option linter.unusedSimpArgs false

namespace tempo_consensus.proofs.claims

open tempo_consensus tempo_consensus.proofs.header tempo_consensus.proofs.read
  tempo_consensus.consensus.block.formal.claims
  CommonwareVerification

/-- The execution block of the block read from `bytes` as `blk` is `blk`. -/
@[simp] theorem block_read (ext : Externals) (blk : Sealed) (bytes : Slice U8) :
    consensus.block.Block.block ext (readBlock blk bytes) = ok blk := by
  unfold consensus.block.Block.block
  exact sealed_block_wrap _ _

/-- Appending a slice to an empty buffer gives a buffer of the slice. -/
theorem extend_empty (bytes : Slice U8) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new U8) bytes =
      ok (buffer bytes) := by
  have hlen : bytes.val.length ≤ Usize.max := bytes.property
  obtain ⟨s', hs', hval, -⟩ := spec_exists (List.clone_spec
    (clone := liftFun1 core.clone.impls.CloneU8.clone) (l := bytes.val) (by intro x _; rfl))
  simp [alloc.vec.Vec.extend_from_slice, hlen, hs', hval]
  simp [buffer, alloc.vec.Vec.from, Slice.eq_iff]

/-- `Encode::encode` of the block read from `bytes`: the bytes its cache holds, which are the
input. -/
theorem encode_read (ext : Externals) (blk : Sealed) (bytes : Slice U8) :
    commonware_codec.codec.Encode.encode.default
        (commonware_codec.codec.Encode.Blanket
          (consensus.block.Block.Insts.Commonware_codecCodecWrite ext)
          (consensus.block.Block.Insts.Commonware_codecCodecEncodeSize ext))
        (readBlock blk bytes) = ok (buffer bytes) := by
  simp [commonware_codec.codec.Encode.encode.default,
    commonware_codec.codec.Encode.encode_mut.default,
    consensus.block.Block.Insts.Commonware_codecCodecEncodeSize.encode_size,
    consensus.block.Block.Insts.Commonware_codecCodecWrite.write,
    consensus.block.Block.encoded_execution_block,
    tempo_payload_types.EncodedBlock.get_or_encode,
    tempo_payload_types.EncodedBlock.get_or_encode_with, CommonwareModels.Arc.deref,
    CommonwareModels.OnceLock.get_or_init, CommonwareModels.AlloyBytes.deref,
    CommonwareModels.Bytes.deref, CommonwareModels.Bytes.len, deref_buffer,
    CommonwareModels.BytesMut.with_capacity, CommonwareModels.BytesMut.len,
    CommonwareModels.BytesMut.freeze, CommonwareModels.BytesMutBufMut.put_slice, extend_empty]

/-- How production hashes a header. -/
abbrev sealable (ext : Externals) :=
  tempo_primitives.header.TempoHeader.Insts.Alloy_primitivesSealedSealable ext

/-- The hash of a sealed header returns: the one it holds, or the one `hash_slow` returns. -/
theorem hash_ok {ext : Externals} (R : Returns ext)
    (h : reth_primitives_traits.header.sealed.SealedHeader tempo_primitives.header.TempoHeader) :
    ∃ v, reth_primitives_traits.header.sealed.SealedHeader.impl.hash (sealable ext) h = ok v := by
  unfold reth_primitives_traits.header.sealed.SealedHeader.impl.hash
    reth_primitives_traits.header.sealed.SealedHeader.hash_ref
  cases hh : h.hash with
  | some v => exact ⟨v, by simp [CommonwareModels.OnceLock.get_or_init]⟩
  | none =>
    obtain ⟨v, hv⟩ := R.hash_slow h.header
    exact ⟨v, by
      simp [CommonwareModels.OnceLock.get_or_init,
        reth_primitives_traits.header.sealed.SealedHeader.hash_ref.closure.Insts.CoreOpsFunctionFnOnceTupleFixedBytes32.call_once,
        hv]⟩

/-- `==` and `!=` of two blocks that were read return, and disagree. They are equal only if
their hashes are, which `q` says. -/
theorem eq_read {ext : Externals} (R : Returns ext) (x y : Sealed) (a b : Slice U8)
    (hx hy : alloy_primitives.bits.fixed.FixedBytes 32#usize) (q : Bool)
    (hxh : reth_primitives_traits.header.sealed.SealedHeader.impl.hash (sealable ext) x.header =
      ok hx)
    (hyh : reth_primitives_traits.header.sealed.SealedHeader.impl.hash (sealable ext) y.header =
      ok hy)
    (hq : ext.bits_fixed_PartialEqFixedBytesFixedBytes_eq hx hy = ok q) :
    ∃ bq, consensus.block.Block.Insts.CoreCmpPartialEqBlock.eq ext (readBlock x a) (readBlock y b) =
        ok (q && bq) ∧
      consensus.block.Block.Insts.CoreCmpPartialEqBlock.ne ext (readBlock x a) (readBlock y b) =
        ok (!(q && bq)) := by
  simp only [consensus.block.Block.Insts.CoreCmpPartialEqBlock.eq,
    consensus.block.Block.Insts.CoreCmpPartialEqBlock.ne,
    core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.Insts.CoreCmpPartialEqSealedOrRecoveredBlock.eq,
    reth_primitives_traits.block.sealed.SealedBlock.Insts.CoreCmpPartialEqSealedBlock.eq,
    reth_primitives_traits.header.sealed.SealedHeader.Insts.CoreCmpPartialEqSealedHeader.eq,
    sealed_block_wrap, bind_ok, hxh, hyh, hq]
  generalize hd : ext.block_PartialEqBlockBodyBlockBody_eq _ _ x.body y.body = d
  obtain ⟨bq, hbq⟩ : ∃ v, d = ok v := by rw [← hd]; exact R.body_eq _ _ _ _
  subst hbq
  exact ⟨bq, by cases q <;> simp, by cases q <;> cases bq <;> simp⟩

-- What `Encode::encode` of a block that was read runs, for `simp`: the instance of `Encode`
-- holds the body of `encode`, so the statement of `encode_read` does not match it.
attribute [local simp] commonware_codec.codec.Encode.encode.default
  commonware_codec.codec.Encode.encode_mut.default
  consensus.block.Block.Insts.Commonware_codecCodecEncodeSize.encode_size
  consensus.block.Block.Insts.Commonware_codecCodecWrite.write
  consensus.block.Block.encoded_execution_block
  tempo_payload_types.EncodedBlock.get_or_encode
  tempo_payload_types.EncodedBlock.get_or_encode_with CommonwareModels.Arc.deref
  CommonwareModels.OnceLock.get_or_init CommonwareModels.AlloyBytes.deref
  CommonwareModels.Bytes.deref CommonwareModels.Bytes.len deref_buffer
  CommonwareModels.BytesMut.with_capacity CommonwareModels.BytesMut.len
  CommonwareModels.BytesMut.freeze CommonwareModels.BytesMutBufMut.put_slice extend_empty

/-- The rule that requires no canonical encoding. -/
abbrev lenient : consensus.block.EncodingRule := { canonical_from := none }

/-- The rule that requires no canonical encoding requires none of any block. -/
theorem req_lenient (ts : U64) : req lenient ts = false := by
  simp [req]

/-- `has_canonical_encoding` of the block read from `bytes` as `blk`: whether the rule requires
the canonical encoding of `blk`. -/
theorem has_canonical_read {ext : Externals} (blk : Sealed) (bytes : Slice U8)
    (th : tempo_primitives.header.TempoHeader) (ts : U64)
    (hth : ext.block_sealed_SealedBlock_header blk = ok th)
    (hts : ext.header_BlockHeaderTempoHeader_timestamp th = ok ts)
    (cfg : consensus.block.EncodingRule) :
    consensus.block.EncodingRule.Insts.Tempo_consensusConsensusBlockFormalLawfulCanonicalRuleBlock.has_canonical_encoding ext cfg (readBlock blk bytes) = ok (req cfg ts) := by
  simp [consensus.block.EncodingRule.Insts.Tempo_consensusConsensusBlockFormalLawfulCanonicalRuleBlock.has_canonical_encoding, consensus.block.EncodingRule.has_canonical_encoding, hth,
    hts, is_canonical_required_eq]

/-- **Round trip.** -/
theorem round_trip_holds :
    lawful%
    consensus.block.Block.Insts.Tempo_consensusConsensusBlockFormalLawfulLawfulBlockEncodingRule
    claim_round_trip := by
  intro ext bytes cfg
  intros
  have R : Returns ext := by constructor <;> assumption
  unfold consensus.block.formal.lawful.LawfulBlock.claim_round_trip.default
  rcases decode_full R bytes cfg cfg with
    ⟨e, -, hrej, -⟩ | ⟨blk, th, ts, v, t, e, -, hth, hts, hv, hacc, -⟩
  · simp [hrej]
  have hw := encode_read ext blk bytes
  by_cases hvb : v.slice = bytes <;> cases t <;> cases hr : req cfg ts <;>
    simp [hacc, hr, hvb, hw, CommonwareModels.Bytes.deref, deref_buffer,
      core.slice.index.Slice.index, slice_eq_u8_ok]

/-- **Canonical encoding.** -/
theorem canonical_encoding_holds :
    lawful%
    consensus.block.Block.Insts.Tempo_consensusConsensusBlockFormalLawfulLawfulBlockEncodingRule
    claim_canonical_encoding := by
  intro ext a b cfg
  intros
  have R : Returns ext := by constructor <;> assumption
  unfold consensus.block.formal.lawful.LawfulBlock.claim_canonical_encoding.default
  obtain ⟨ob, hob⟩ : ∃ o, decode ext b cfg = ok o := by
    rcases decode_full R b cfg cfg with ⟨_, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  rcases decode_full R a cfg lenient with
    ⟨e, -, hrej, -⟩ | ⟨x, thx, tsx, vx, tx, ex, ex0, hthx, htsx, hvx, hax, hax0⟩
  · simp [hrej, hob]
  rcases decode_full R b cfg lenient with
    ⟨e, -, hrej, -⟩ | ⟨y, thy, tsy, vy, ty, ey, ey0, hthy, htsy, hvy, hay, hay0⟩
  · by_cases hxa : vx.slice = a <;> cases tx <;> cases hrx : req cfg tsx <;>
      simp [hax, hxa, hrx, hrej]
  rw [req_lenient] at hax0 hay0
  have hcx := has_canonical_read x a thx tsx hthx htsx cfg
  have hcy := has_canonical_read y b thy tsy hthy htsy cfg
  obtain ⟨hx, hxh⟩ := hash_ok R x.header
  obtain ⟨hy, hyh⟩ := hash_ok R y.header
  obtain ⟨q, hq⟩ := R.hash_eq hx hy
  obtain ⟨bq, heq, hne⟩ := eq_read R x y a b hx hy q hxh hyh hq
  by_cases hxa : vx.slice = a <;> by_cases hyb : vy.slice = b <;> cases tx <;> cases ty <;>
    cases hrx : req cfg tsx <;> cases hry : req cfg tsy <;>
    try (simp [hax, hay, hrx, hry, hxa, hyb, hcx, hcy]; done)
  cases q
  · simp [hax, hay, hrx, hry, hxa, hyb, hcx, hcy, hne]
  cases bq
  · simp [hax, hay, hrx, hry, hxa, hyb, hcx, hcy, hne]
  by_cases hab : a = b
  · simp [hax, hay, hrx, hry, hxa, hyb, hcx, hcy, hne, core.slice.index.Slice.index,
      slice_eq_u8_ok, eq_true hab]
  have hd : consensus.block.EncodingRule.Insts.CoreDefaultDefault.default = ok lenient := by
    simp [consensus.block.EncodingRule.Insts.CoreDefaultDefault.default,
      CommonwareModels.Option.default]
  simp [hax, hay, hrx, hry, hxa, hyb, hcx, hcy, hne, core.slice.index.Slice.index,
    slice_eq_u8_ok, hab, consensus.block.Block.Insts.Tempo_consensusConsensusBlockFormalLawfulLawfulBlockEncodingRule.excepted, terms.hash_collides, hd, hax0, hay0,
    reth_primitives_traits.block.sealed.SealedBlock.hash, hxh, hyh, hq, hvx, hvy,
    alloc.vec.Vec.index, slice_ne_ok]

/-- **`Write` writes the encoding of the block.** -/
theorem write_is_encoding_holds : claim% write_is_encoding := by
  intro ext bytes cfg
  intros
  have R : Returns ext := by constructor <;> assumption
  unfold write_is_encoding
  rcases decode_full R bytes cfg cfg with
    ⟨e, -, hrej, -⟩ | ⟨blk, th, ts, v, t, e, -, hth, hts, hv, hacc, -⟩
  · simp [hrej]
  have hw := encode_read ext blk bytes
  have hc := has_canonical_read blk bytes th ts hth hts cfg
  by_cases hvb : v.slice = bytes <;> cases t <;> cases hr : req cfg ts <;>
    simp [hacc, hc, hr, hvb, hv, hw, CommonwareModels.Bytes.deref, deref_buffer,
      core.slice.index.Slice.index, alloc.vec.Vec.index, slice_eq_u8_ok]

end tempo_consensus.proofs.claims
