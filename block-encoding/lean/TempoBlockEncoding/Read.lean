import TempoBlockEncoding.Alloy
import CommonwareVerification.Slice

/-! # `Block::read_cfg`

What the extracted `Block::read_cfg` computes on an `Input`, for every behavior of the functions
that are left abstract (the fields of `Externals`), provided they return (`Returns`). Its loop
either fails, with an error that does not depend on the rule, or ends in the code after the loop.
That code rejects a block whose encoding the rule requires to be canonical and is not the bytes
read, and otherwise returns a block that wraps the decoded execution block and caches the bytes.
Checked; nothing here is trusted. Like `Slice.lean`'s lemmas need, this file is not a module.
-/

open Aeneas Aeneas.Std Result

set_option linter.unusedSimpArgs false

namespace tempo_consensus.proofs.read

open tempo_consensus tempo_consensus.proofs tempo_consensus.proofs.header
  tempo_consensus.proofs.alloy

/-- The fields of `Externals` return on every input: the hypotheses of `claim%`. -/
structure Returns (ext : Externals) : Prop where
  header : ∀ b, ∃ v, ext.block_sealed_SealedBlock_header b = ok v
  timestamp : ∀ h, ∃ v, ext.header_BlockHeaderTempoHeader_timestamp h = ok v
  encode : ∀ b, ∃ v, ext.encode_encode b = ok v
  decode_sealed : ∀ {T H : Type} (i1 : reth_primitives_traits.transaction.signed.SignedTransaction T)
    (i2 : reth_primitives_traits.block.header.BlockHeader H) (s : Slice U8),
    ∃ v, ext.block_BlockBlockHBlockBodyT_decode_sealed i1 i2 s = ok v
  hash_eq : ∀ a b, ∃ v, ext.bits_fixed_PartialEqFixedBytesFixedBytes_eq a b = ok v
  body_eq : ∀ {T H : Type} (i1 : core.cmp.PartialEq T T) (i2 : core.cmp.PartialEq H H)
    (x y : alloy_consensus.block.BlockBody T H),
    ∃ v, ext.block_PartialEqBlockBodyBlockBody_eq i1 i2 x y = ok v
  hash_slow : ∀ h, ∃ v, ext.header_SealableTempoHeader_hash_slow h = ok v
  body : ∀ b, ∃ v, ext.block_sealed_SealedBlock_body b = ok v
  validate : ∀ b h, ∃ v, ext.consensus_validate_body_against_header b h = ok v
  from_tempo : ∀ e, ∃ v, ext.consensus_error_FromConsensusErrorTempoConsensusError_from e = ok v
  deref_header : ∀ b, ∃ v, ext.block_sealed_DerefSealedBlockClause0_Header_deref b = ok v
  bal : ∀ h, ∃ v, ext.header_BlockHeaderTempoHeader_block_access_list_hash h = ok v
  from_error : ∀ e, ∃ v, ext.consensus_block_FromErrorConsensusError_from e = ok v
  encode_closure : ∀ {T : Type} c u, ∃ v,
    ext.EncodedBlock_get_or_encode_FnOnceclosureTupleBytes_call_once (T := T) c u = ok v
  closure : ∀ {T0 : Type} (i : commonware_codec.buf.Buf T0) c e, ∃ v,
    ext.consensus_block_ReadBlockEncodingRule_read_cfg_FnOnceclosureTupleErrorError_call_once
      i c e = ok v
  closure_2 : ∀ {T0 : Type} (i : commonware_codec.buf.Buf T0) c e, ∃ v,
    ext.consensus_block_ReadBlockEncodingRule_read_cfg_FnOnceclosure_2TupleError_call_once
      i c e = ok v
  closure_3 : ∀ {T0 : Type} (i : commonware_codec.buf.Buf T0) c e, ∃ v,
    ext.consensus_block_ReadBlockEncodingRule_read_cfg_FnOnceclosure_3TupleErrorError_call_once
      i c e = ok v
  closure_4 : ∀ {T0 : Type} (i : commonware_codec.buf.Buf T0) c e, ∃ v,
    ext.consensus_block_ReadBlockEncodingRule_read_cfg_FnOnceclosure_4TupleErrorError_call_once
      i c e = ok v
  closure_1 : ∀ {T0 : Type} (i : commonware_codec.buf.Buf T0) c e, ∃ v,
    ext.consensus_block_ReadBlockEncodingRule_read_cfg_FnOnceclosure_1TupleErrorError_call_once
      i c e = ok v

/-- The loop of `Block::read_cfg` on an `Input`. -/
abbrev loop (ext : Externals) (cfg : consensus.block.EncodingRule) (bytes : CommonwareModels.Bytes)
    (tx : Slice U8) (c : Usize) :=
  consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop
    commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf ext cfg bytes tx c

/-- The empty slice. -/
def emp : Slice U8 := Slice.new U8

/-- The code after the loop of `Block::read_cfg`: the loop on no transactions. -/
def finish (ext : Externals) (cfg : consensus.block.EncodingRule) (bytes : CommonwareModels.Bytes) :=
  loop ext cfg bytes emp 0#usize

/-- On no transactions, the loop runs the code after it. -/
theorem loop_empty (ext : Externals) (cfg : consensus.block.EncodingRule)
    (bytes : CommonwareModels.Bytes) (tx : Slice U8) (c : Usize) (h : tx.val = []) :
    loop ext cfg bytes tx c = finish ext cfg bytes := by
  unfold finish loop
  rw [consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
  conv_rhs => rw [consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
  simp [h, emp]

/-- The transaction count does not overflow. -/
theorem add_one (c : Usize) (h : c.val ≤ 65536) : ∃ c1, c + 1#usize = ok c1 ∧ c1.val = c.val + 1 := by
  have : (c + 1#usize) ⦃ c1 => c1.val = c.val + 1 ⦄ := by
    step*
  exact spec_exists this

/-- `get(1..)` of a slice. -/
theorem get_from_one (s : Slice U8) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := 1#usize } =
      ok (if s.val = [] then none else some (s.drop 1#usize)) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  cases h : s.val <;> simp [h]

/-- `[n..]` of a slice that holds `n` elements. -/
theorem index_from (s : Slice U8) (n : Usize) (h : n.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := n } s = ok (s.drop n) := by
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index, h]

/-- The loop of `Block::read_cfg` fails with an error that does not depend on the rule, or ends
in the code after the loop. -/
theorem loop_spec {ext : Externals} (R : Returns ext) (bytes : CommonwareModels.Bytes) :
    ∀ (n : Nat) (tx : Slice U8) (c : Usize), tx.val.length = n → c.val ≤ 65536 →
      (∃ e, ∀ cfg, loop ext cfg bytes tx c = ok (.Err e)) ∨
      (∀ cfg, loop ext cfg bytes tx c = finish ext cfg bytes) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro tx c hn hc
  by_cases he : tx.val = []
  · right
    intro cfg
    rw [loop_empty _ _ _ _ _ he]
  obtain ⟨c1, hc1, hc1v⟩ := add_one c hc
  have hlen : 0 < tx.val.length := List.length_pos_iff.mpr he
  have hl0 : ¬ tx.val.length = 0 := by omega
  by_cases hmax : c1 > tempo_evm.consensus.MAX_BLOCK_TRANSACTIONS
  · left
    refine ⟨.Invalid (toStr "Block") CommonwareModels.consensus.block.TOO_MANY_TRANSACTIONS,
      fun cfg => ?_⟩
    have h2 : ¬ c1.val ≤ tempo_evm.consensus.MAX_BLOCK_TRANSACTIONS.val := by scalar_tac
    rw [loop, consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
    simp [he, hl0, hc1, h2]
  have h2 : c1.val ≤ tempo_evm.consensus.MAX_BLOCK_TRANSACTIONS.val := by scalar_tac
  have h3 : ¬ tempo_evm.consensus.MAX_BLOCK_TRANSACTIONS.val < c1.val := by omega
  have hc1' : c1.val ≤ 65536 := by
    simp only [tempo_evm.consensus.MAX_BLOCK_TRANSACTIONS] at h2; scalar_tac
  obtain ⟨⟨r, rest⟩, hdec, hpost⟩ := decode_ok tx
  rcases r with hd | e0
  swap
  · obtain ⟨e', he'⟩ := R.closure_1
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () e0
    left
    refine ⟨e', fun cfg => ?_⟩
    rw [loop, consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
    simp [he, hl0, hc1, h2, h3, hdec, he', core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨k, hparse, hrest⟩ := hpost
  simp only at hparse hrest
  obtain ⟨hA, hB, -⟩ := parse_bound hparse
  have hrl : rest.val.length = tx.val.length - k := by rw [hrest]; simp
  by_cases hlist : hd.list = true
  · -- a legacy transaction: a list
    have hk1 := hB hlist
    have hidx := index_from rest hd.payload_length (by omega)
    have hlt : (rest.drop hd.payload_length).val.length < n := by simp; omega
    rcases ih _ hlt (rest.drop hd.payload_length) c1 rfl hc1' with ⟨e, hE⟩ | hF
    · left
      refine ⟨e, fun cfg => ?_⟩
      rw [loop, consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
      simp [he, hl0, hc1, h2, h3, hdec, core.result.Result.Insts.CoreOpsTry.branch, hlist, hidx,
        hE cfg]
    · right
      intro cfg
      rw [loop, consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
      simp [he, hl0, hc1, h2, h3, hdec, core.result.Result.Insts.CoreOpsTry.branch, hlist, hidx,
        hF cfg]
  · -- a typed transaction: a type byte and a list, after a string header or not
    have hget := get_from_one rest
    by_cases hre : rest.val = []
    · obtain ⟨e', he'⟩ := R.closure_2
        commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () ()
      left
      refine ⟨e', fun cfg => ?_⟩
      rw [loop, consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
      simp [he, hl0, hc1, h2, h3, hdec, he', hlist, hget, hre, core.result.Result.map_err,
        CommonwareModels.Option.ok_or_else,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp only [hre, ite_false] at hget
    obtain ⟨r3, val2, hdb, hdbp⟩ := decode_bytes_ok (rest.drop 1#usize) true
    rcases r3 with p | e3
    swap
    · obtain ⟨e', he'⟩ := R.closure_1
        commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () e3
      left
      refine ⟨e', fun cfg => ?_⟩
      rw [loop, consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
      simp [he, hl0, hc1, h2, h3, hdec, he', hlist, hget, hdb, core.result.Result.map_err,
        CommonwareModels.Option.ok_or_else,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    have hv2 := hdbp p rfl
    have hrpos : 0 < rest.val.length := by cases h : rest.val <;> simp_all
    have hlt : val2.val.length < n := by
      have : (rest.drop 1#usize).val.length = rest.val.length - 1 := by simp
      omega
    have hloop : ∀ cfg, loop ext cfg bytes tx c = loop ext cfg bytes val2 c1 := by
      intro cfg
      conv_lhs =>
        rw [loop, consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop]
      simp [he, hl0, hc1, h2, h3, hdec, hlist, hget, hdb, core.result.Result.map_err,
        CommonwareModels.Option.ok_or_else,
        core.result.Result.Insts.CoreOpsTry.branch]
    rcases ih _ hlt val2 c1 rfl hc1' with ⟨e, hE⟩ | hF
    · left
      exact ⟨e, fun cfg => by rw [hloop cfg]; exact hE cfg⟩
    · right
      intro cfg
      rw [hloop cfg, hF cfg]

/-- Whether `rule` requires the canonical encoding of a block with timestamp `ts`. -/
def req (cfg : consensus.block.EncodingRule) (ts : U64) : Bool :=
  match cfg.canonical_from with
  | none => false
  | some a => decide (ts ≥ a)

/-- `is_canonical_required` returns `req`. -/
theorem is_canonical_required_eq (cfg : consensus.block.EncodingRule) (ts : U64) :
    consensus.block.EncodingRule.is_canonical_required cfg ts = ok (req cfg ts) := by
  unfold consensus.block.EncodingRule.is_canonical_required req
  split <;> simp_all

/-- The error of a block that is not in its canonical encoding. -/
abbrev notCanonical : CommonwareModels.CodecError :=
  .Invalid (toStr "Block") consensus.block.NOT_CANONICAL

/-- The execution block that `decode_sealed` returns. -/
abbrev Sealed := reth_primitives_traits.block.sealed.SealedBlock
  tempo_primitives.header.TempoHeader
  (alloy_consensus.block.BlockBody tempo_primitives.transaction.envelope.TempoTxEnvelope
    tempo_primitives.header.TempoHeader)

/-- The implementations of reth's `Block` for the execution block. -/
abbrev BlockImpl := reth_primitives_traits.block.Block
  (alloy_consensus.block.Block tempo_primitives.transaction.envelope.TempoTxEnvelope
    tempo_primitives.header.TempoHeader)
  tempo_primitives.header.TempoHeader
  (alloy_consensus.block.BlockBody tempo_primitives.transaction.envelope.TempoTxEnvelope
    tempo_primitives.header.TempoHeader)
  tempo_primitives.transaction.envelope.TempoTxEnvelope

/-- The block that wraps the execution block `blk` without recovered senders. -/
abbrev wrap (blk : Sealed) := reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.Sealed
  (B := alloy_consensus.block.Block tempo_primitives.transaction.envelope.TempoTxEnvelope
    tempo_primitives.header.TempoHeader)
  (Clause0_Clause9_Transaction := tempo_primitives.transaction.envelope.TempoTxEnvelope) blk

/-- The sealed block of a wrapped execution block is that block. -/
@[simp] theorem sealed_block_wrap (BI : BlockImpl) (blk : Sealed) :
    reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.sealed_block BI
      (wrap blk) = ok blk := by
  simp [reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.sealed_block,
    CommonwareModels.Arc.deref]

/-- A cache of the encoding of `blk` returns bytes: the ones it holds, or the ones the encoder
returns. -/
theorem get_or_encode_ok {ext : Externals} (R : Returns ext)
    (enc : tempo_payload_types.EncodedBlock) (blk : Sealed) :
    ∃ b, tempo_payload_types.EncodedBlock.get_or_encode ext enc blk = ok b := by
  unfold tempo_payload_types.EncodedBlock.get_or_encode
    tempo_payload_types.EncodedBlock.get_or_encode_with
  cases enc with
  | some b => exact ⟨b, by simp [CommonwareModels.Arc.deref, CommonwareModels.OnceLock.get_or_init]⟩
  | none =>
    obtain ⟨v, hv⟩ := R.encode_closure (T := Sealed) blk ()
    exact ⟨v, by simp [CommonwareModels.Arc.deref, CommonwareModels.OnceLock.get_or_init, hv]⟩

/-- `Block::try_from_execution_block_with_encoded_cache` on the execution block `blk` returns,
and a block it returns wraps `blk`. -/
theorem construct_spec {ext : Externals} (R : Returns ext) (BI : BlockImpl) (blk : Sealed)
    (enc : tempo_payload_types.EncodedBlock) :
    ∃ r, consensus.block.Block.try_from_execution_block_with_encoded_cache
        (core.convert.IntoFrom
          (reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.Insts.CoreConvertFromSealedBlock
            BI)) ext blk enc = ok r ∧
      ∀ block, r = .Ok block → block = ⟨wrap blk, enc⟩ := by
  unfold consensus.block.Block.try_from_execution_block_with_encoded_cache
  simp only [core.convert.IntoFrom.into,
    reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.Insts.CoreConvertFromSealedBlock.from,
    reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.sealed,
    reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.Insts.CoreOpsDerefDerefSealedBlock.deref,
    CommonwareModels.Arc.new, bind_ok, sealed_block_wrap]
  obtain ⟨bb, hbb⟩ := R.body blk
  obtain ⟨th, hth⟩ := R.header blk
  obtain ⟨r, hr⟩ := R.validate bb th
  simp only [hbb, hth, hr, bind_ok]
  rcases r with u | e
  swap
  · obtain ⟨e', he'⟩ := R.from_error e
    exact ⟨.Err e', by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, he'], by simp⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  by_cases hmax : alloc.vec.Vec.len bb.transactions > tempo_evm.consensus.MAX_BLOCK_TRANSACTIONS
  · obtain ⟨ce, hce⟩ := R.from_tempo
      (.TooManyTransactions (alloc.vec.Vec.len bb.transactions)
        tempo_evm.consensus.MAX_BLOCK_TRANSACTIONS)
    obtain ⟨e', he'⟩ := R.from_error ce
    exact ⟨.Err e', by simp [hmax, hce, he', core.convert.IntoFrom.into], by simp⟩
  obtain ⟨th1, hth1⟩ := R.deref_header blk
  obtain ⟨o, ho⟩ := R.bal th1
  cases o with
  | some x =>
    obtain ⟨e', he'⟩ := R.from_error .BlockAccessListHashUnexpected
    exact ⟨.Err e', by simp [hmax, hth1, ho, he', core.convert.IntoFrom.into], by simp⟩
  | none =>
    obtain ⟨b2, hb1⟩ := get_or_encode_ok R enc blk
    by_cases hbig : reth_consensus_common.validation.MAX_RLP_BLOCK_SIZE.val < b2.val.length
    · obtain ⟨e', he'⟩ := R.from_error
        (.BlockTooLarge (alloc.vec.Vec.len b2) reth_consensus_common.validation.MAX_RLP_BLOCK_SIZE)
      exact ⟨.Err e', by
        simp at he'
        simp [hmax, hth1, ho, he', core.convert.IntoFrom.into,
          consensus.block.Block.from_execution_block_unchecked_with_encoded_cache,
          consensus.block.Block.encoded_execution_block, hb1, CommonwareModels.AlloyBytes.deref,
          CommonwareModels.Bytes.len,
          hbig], by simp⟩
    · exact ⟨.Ok ⟨wrap blk, enc⟩, by
        simp [hmax, hth1, ho, core.convert.IntoFrom.into,
          consensus.block.Block.from_execution_block_unchecked_with_encoded_cache,
          consensus.block.Block.encoded_execution_block, hb1, CommonwareModels.AlloyBytes.deref,
          CommonwareModels.Bytes.len,
          hbig], by intro block h; cases h; rfl⟩

/-- The end of `Block::read_cfg`: the validation of the decoded block, for the implementation
`BI` of reth's `Block` that the call names. It depends on neither the rule nor the flag. -/
def tail (BI : BlockImpl) (ext : Externals) (blk : Sealed) (bytes : CommonwareModels.Bytes) :
    Result (core.result.Result consensus.block.Block CommonwareModels.CodecError) := do
  let b ← core.convert.IntoFrom.into alloy_primitives.bytes_.Bytes.Insts.CoreConvertFromBytes bytes
  let encoded ← tempo_payload_types.EncodedBlock.new b
  let r ← consensus.block.Block.try_from_execution_block_with_encoded_cache
    (core.convert.IntoFrom
      (reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.Insts.CoreConvertFromSealedBlock
        BI)) ext blk encoded
  core.result.Result.map_err
    (consensus.block.ReadBlockEncodingRule.read_cfg.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf ext) r ()

/-- The validation returns, and a block it returns wraps the decoded block. -/
theorem tail_ok {ext : Externals} (R : Returns ext) (BI : BlockImpl) (blk : Sealed)
    (bytes : CommonwareModels.Bytes) :
    ∃ res, tail BI ext blk bytes = ok res ∧
      ∀ block, res = .Ok block → block = ⟨wrap blk, some bytes⟩ := by
  unfold tail
  have hb : CommonwareModels.AlloyBytes.from bytes = ok bytes := rfl
  have hen : tempo_payload_types.EncodedBlock.new bytes = ok (some bytes) := by
    simp [tempo_payload_types.EncodedBlock.new, CommonwareModels.OnceLock.from,
      CommonwareModels.Arc.new]
  obtain ⟨r, hr, hw⟩ := construct_spec R BI blk (some bytes)
  rcases r with v | e
  · exact ⟨.Ok v, by simp [core.convert.IntoFrom.into, hb, hen, hr, core.result.Result.map_err],
      fun block h => hw block (by cases h; rfl)⟩
  · obtain ⟨e', he'⟩ := R.closure_4
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () e
    exact ⟨.Err e', by
      simp [core.convert.IntoFrom.into, hb, hen, hr, core.result.Result.map_err, he'], by simp⟩

/-- The validation does not depend on the implementation of reth's `Block`. -/
theorem tail_indep (BI BI' : BlockImpl) (ext : Externals) (blk : Sealed)
    (bytes : CommonwareModels.Bytes) : tail BI ext blk bytes = tail BI' ext blk bytes := by
  unfold tail consensus.block.Block.try_from_execution_block_with_encoded_cache
  simp only [core.convert.IntoFrom.into,
    reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.Insts.CoreConvertFromSealedBlock.from,
    reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.sealed,
    reth_primitives_traits.block.sealed_or_recovered.SealedOrRecoveredBlock.Insts.CoreOpsDerefDerefSealedBlock.deref,
    CommonwareModels.Arc.new, bind_ok, sealed_block_wrap]

/-- Byte slices differ when their values do. -/
theorem slice_ne_ok (s1 s2 : Slice U8) :
    core.cmp.PartialEq.ne.trait_default
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s1 s2 = ok (decide (s1 ≠ s2)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    CommonwareVerification.slice_eq_u8_ok]

/-- What the code after the loop returns under the rule `c`, for a decoded block `blk` with
timestamp `ts` that encodes to `v`: it rejects exactly when the rule requires the canonical
encoding of the block and `v` is not the bytes read, and validates the block otherwise. -/
def Finishes (ext : Externals) (bytes : CommonwareModels.Bytes) (blk : Sealed) (ts : U64)
    (v : alloc.vec.Vec U8) (BI : BlockImpl) (c : consensus.block.EncodingRule) : Prop :=
  ((req c ts && decide (v.slice ≠ alloc.vec.Vec.deref bytes)) = true →
    finish ext c bytes = ok (.Err notCanonical)) ∧
  ((req c ts && decide (v.slice ≠ alloc.vec.Vec.deref bytes)) = false →
    finish ext c bytes = tail BI ext blk bytes)

/-- The code after the loop, under two rules: it fails when `decode_sealed` does, with the same
error; otherwise both runs decode the same block, and each rejects it or validates it as
`Finishes` says. -/
theorem finish_spec {ext : Externals} (R : Returns ext) (bytes : CommonwareModels.Bytes)
    (cfg cfg' : consensus.block.EncodingRule) :
    (∃ e, finish ext cfg bytes = ok (.Err e) ∧ finish ext cfg' bytes = ok (.Err e)) ∨
    (∃ blk th ts v BI, ext.block_sealed_SealedBlock_header blk = ok th ∧
      ext.header_BlockHeaderTempoHeader_timestamp th = ok ts ∧
      ext.encode_encode blk = ok v ∧
      Finishes ext bytes blk ts v BI cfg ∧ Finishes ext bytes blk ts v BI cfg') := by
  unfold Finishes finish loop
  rw [consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop.eq_def
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf ext cfg bytes emp 0#usize,
    consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg_loop.eq_def
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf ext cfg' bytes emp 0#usize]
  simp only [emp, core.slice.Slice.is_empty, Slice.length, Slice.new_val, List.length_nil,
    decide_true, bind_ok, ite_true, CommonwareModels.Bytes.as_ref]
  generalize hd : ext.block_BlockBlockHBlockBodyT_decode_sealed _ _ (alloc.vec.Vec.deref bytes) = d
  obtain ⟨⟨r, rest⟩, hv⟩ : ∃ v, d = ok v := by rw [← hd]; exact R.decode_sealed _ _ _
  subst hv
  rcases r with blk | e
  · right
    obtain ⟨th, hth⟩ := R.header blk
    obtain ⟨ts, hts⟩ := R.timestamp th
    obtain ⟨v, hv⟩ := R.encode blk
    refine ⟨blk, th, ts, v, ?_, hth, hts, hv, ?_, ?_⟩
    rotate_left
    · constructor
      · intro h
        have h1 : req cfg ts = true := by revert h; cases req cfg ts <;> simp
        have h2 : v.slice ≠ alloc.vec.Vec.deref bytes := by revert h; simp [h1]
        simp [core.result.Result.Insts.CoreOpsTry.branch, consensus.block.EncodingRule.has_canonical_encoding,
          hth, hts, is_canonical_required_eq, h1,
          hv, alloc.vec.Vec.index, CommonwareModels.Bytes.deref, core.slice.index.Slice.index,
          slice_ne_ok, h2]
      · intro h
        cases h1 : req cfg ts
        · simp [core.result.Result.Insts.CoreOpsTry.branch, consensus.block.EncodingRule.has_canonical_encoding,
          hth, hts, is_canonical_required_eq, h1]
          rfl
        · have h2 : v.slice = alloc.vec.Vec.deref bytes := by revert h; simp [h1]
          simp [core.result.Result.Insts.CoreOpsTry.branch, consensus.block.EncodingRule.has_canonical_encoding,
          hth, hts, is_canonical_required_eq,
            h1, hv, alloc.vec.Vec.index, CommonwareModels.Bytes.deref,
            core.slice.index.Slice.index, slice_ne_ok, h2]
          rfl
    · constructor
      · intro h
        have h1 : req cfg' ts = true := by revert h; cases req cfg' ts <;> simp
        have h2 : v.slice ≠ alloc.vec.Vec.deref bytes := by revert h; simp [h1]
        simp [core.result.Result.Insts.CoreOpsTry.branch, consensus.block.EncodingRule.has_canonical_encoding,
          hth, hts, is_canonical_required_eq, h1,
          hv, alloc.vec.Vec.index, CommonwareModels.Bytes.deref, core.slice.index.Slice.index,
          slice_ne_ok, h2]
      · intro h
        cases h1 : req cfg' ts
        · simp [core.result.Result.Insts.CoreOpsTry.branch, consensus.block.EncodingRule.has_canonical_encoding,
          hth, hts, is_canonical_required_eq, h1]
          rfl
        · have h2 : v.slice = alloc.vec.Vec.deref bytes := by revert h; simp [h1]
          simp [core.result.Result.Insts.CoreOpsTry.branch, consensus.block.EncodingRule.has_canonical_encoding,
          hth, hts, is_canonical_required_eq,
            h1, hv, alloc.vec.Vec.index, CommonwareModels.Bytes.deref,
            core.slice.index.Slice.index, slice_ne_ok, h2]
          rfl
  · left
    obtain ⟨e', he'⟩ := R.closure_3
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () e
    refine ⟨e', ?_, ?_⟩ <;>
      simp [he', core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The loop of `Block::read_cfg` returns. -/
theorem loop_returns {ext : Externals} (R : Returns ext) (bytes : CommonwareModels.Bytes)
    (tx : Slice U8) (c : Usize) (hc : c.val ≤ 65536)
    (cfg : consensus.block.EncodingRule) : ∃ r, loop ext cfg bytes tx c = ok r := by
  rcases loop_spec R bytes _ tx c rfl hc with ⟨e, hE⟩ | hF
  · exact ⟨_, hE cfg⟩
  · rw [hF cfg]
    rcases finish_spec R bytes cfg cfg with ⟨e, he, -⟩ | ⟨blk, th, ts, v, BI, -, -, -, ⟨h1, h2⟩, -⟩
    · exact ⟨_, he⟩
    · cases h : (req cfg ts && decide (v.slice ≠ alloc.vec.Vec.deref bytes))
      · rw [h2 h]
        obtain ⟨res, hres, -⟩ := tail_ok R BI blk bytes
        exact ⟨_, hres⟩
      · exact ⟨_, h1 h⟩

/-- A buffer holding `bytes`. -/
def buffer (bytes : Slice U8) : CommonwareModels.Bytes := { slice := bytes }

/-- The contents of the buffer holding `bytes`. -/
theorem deref_buffer (bytes : Slice U8) : alloc.vec.Vec.deref (buffer bytes) = bytes := by
  simp [Slice.eq_iff, alloc.vec.Vec.deref, buffer, alloc.vec.Vec.val]

/-- The copy loop of `copy_to_bytes` on a `Copying` that holds `i` bytes: the first `i` bytes, and
the input after them. -/
theorem copy_loop (bytes : Slice U8) (i : Usize) (h : i.val ≤ bytes.val.length) :
    CommonwareModels.Buf.copy_to_bytes.loop commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.remaining commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.chunk commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.advance
        i.val bytes i [] = ok (bytes.val.take i.val, bytes.drop i) := by
  by_cases h0 : i.val = 0
  · unfold CommonwareModels.Buf.copy_to_bytes.loop
    have hd : bytes.drop i = bytes := by simp [Slice.eq_iff, h0]
    simp [h0, hd, commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.remaining, CommonwareModels.SliceBuf.remaining]
  · obtain ⟨n, hn⟩ : ∃ n, i.val = n + 1 := ⟨i.val - 1, by omega⟩
    have hk : (if bytes.val.length ≤ i.val then Slice.len bytes else i) = i := by
      split
      · scalar_tac
      · rfl
    have hne : ¬ bytes.val = [] := by
      intro hb
      simp [hb] at h
      omega
    have hlt : ¬ bytes.val.length < i.val := by omega
    obtain ⟨z, hz, hzv⟩ : ∃ z, i - i = ok z ∧ z.val = 0 := by
      have : (i - i) ⦃ z => z.val = 0 ⦄ := by step*
      exact spec_exists this
    rw [hn]
    unfold CommonwareModels.Buf.copy_to_bytes.loop
    unfold CommonwareModels.Buf.copy_to_bytes.loop
    simp [h0, hlt, hne, hk, hz, hzv, commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.remaining, commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.chunk, commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.advance,
      CommonwareModels.SliceBuf.remaining, CommonwareModels.SliceBuf.chunk,
      CommonwareModels.SliceBuf.advance]
    rw [hn]

/-- The first `i` bytes of `bytes`, as a slice. -/
def firstBytes (bytes : Slice U8) (i : Usize) : Slice U8 :=
  Slice.from (bytes.val.take i.val) (by
    have := bytes.property
    simp)

/-- `Decode::decode_cfg` for `Block` on a `Copying`: what production runs to decode a block
from bytes. -/
abbrev decode (ext : Externals) (bytes : Slice U8) (cfg : consensus.block.EncodingRule) :=
  commonware_codec.codec.Decode.decode_cfg.default
    (commonware_codec.codec.Decode.Blanket
      (consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule ext))
    (commonware_codec.buf.Input.Blanket commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf)
    bytes cfg

/-- What `Decode::decode_cfg` computes for `Block`. Either the reader rejects the input under
every rule, or it reaches the code after the loop, on a buffer of the whole input. -/
theorem decode_spec {ext : Externals} (R : Returns ext) (bytes : Slice U8) :
    (∀ cfg, ∃ e, decode ext bytes cfg = ok (.Err e)) ∨
    (∀ cfg, decode ext bytes cfg = finish ext cfg (buffer bytes)) := by
  obtain ⟨⟨r, rest⟩, hdec, hpost⟩ := decode_ok bytes
  rcases r with hd | e0
  swap
  · obtain ⟨e', he'⟩ := R.closure
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () e0
    left
    intro cfg
    refine ⟨e', ?_⟩
    simp [decode, commonware_codec.codec.Decode.decode_cfg.default,
      commonware_codec.buf.Input.Blanket, core.convert.IntoFrom.into,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg,
      CommonwareModels.MutBuf.chunk,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.chunk, CommonwareModels.SliceBuf.chunk, hdec, he',
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨k, hparse, -⟩ := hpost
  obtain ⟨i, hi⟩ := length_with_payload_ok bytes hd k hparse
  by_cases hgt : i.val > bytes.val.length
  · left
    intro cfg
    refine ⟨.EndOfBuffer, ?_⟩
    simp [decode, commonware_codec.codec.Decode.decode_cfg.default,
      commonware_codec.buf.Input.Blanket, core.convert.IntoFrom.into,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg,
      CommonwareModels.MutBuf.chunk, CommonwareModels.MutBuf.remaining,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.chunk,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.remaining,
      CommonwareModels.SliceBuf.chunk, CommonwareModels.SliceBuf.remaining, hdec, hi, hgt,
      core.result.Result.Insts.CoreOpsTry.branch]
  have hcopy := copy_loop bytes i (by omega)
  have hle : (bytes.val.take i.val).length ≤ Usize.max := by
    have := bytes.property
    simp
  obtain ⟨pre, hpredef⟩ : ∃ pre, pre = firstBytes bytes i := ⟨_, rfl⟩
  have hpre : pre.val = bytes.val.take i.val := by rw [hpredef]; simp [firstBytes]
  have hvec : alloc.vec.Vec.from (bytes.val.take i.val) hle = buffer pre := by rw [hpredef]; rfl
  have hgt' : ¬ bytes.val.length < i.val := by omega
  -- the three steps: into the block, past its header and into its transactions
  have hpre' : alloc.vec.Vec.deref (buffer pre) = pre := deref_buffer pre
  obtain ⟨r2, x2, h2, -⟩ := decode_bytes_ok pre true
  rcases r2 with val1 | e2
  swap
  · obtain ⟨e', he'⟩ := R.closure_1
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () e2
    left
    intro cfg
    refine ⟨e', ?_⟩
    simp [decode, commonware_codec.codec.Decode.decode_cfg.default,
      commonware_codec.buf.Input.Blanket, core.convert.IntoFrom.into,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg,
      CommonwareModels.MutBuf.chunk, CommonwareModels.MutBuf.remaining,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.chunk,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.remaining,
      CommonwareModels.SliceBuf.chunk, CommonwareModels.SliceBuf.remaining, hdec, hi, hgt',
      core.result.Result.Insts.CoreOpsTry.branch, hcopy, hle, hvec, CommonwareModels.Bytes.as_ref, hpre', h2,
      he', core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨r4, val2, h4, -⟩ := decode_bytes_ok val1 true
  rcases r4 with x4 | e4
  swap
  · obtain ⟨e', he'⟩ := R.closure_1
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () e4
    left
    intro cfg
    refine ⟨e', ?_⟩
    simp [decode, commonware_codec.codec.Decode.decode_cfg.default,
      commonware_codec.buf.Input.Blanket, core.convert.IntoFrom.into,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg,
      CommonwareModels.MutBuf.chunk, CommonwareModels.MutBuf.remaining,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.chunk,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.remaining,
      CommonwareModels.SliceBuf.chunk, CommonwareModels.SliceBuf.remaining, hdec, hi, hgt',
      core.result.Result.Insts.CoreOpsTry.branch, hcopy, hle, hvec, CommonwareModels.Bytes.as_ref, hpre', h2,
      h4, he', core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨r6, x6, h6, -⟩ := decode_bytes_ok val2 true
  rcases r6 with val3 | e6
  swap
  · obtain ⟨e', he'⟩ := R.closure_1
      commonware_codec.buf.Copying.Insts.Commonware_codecBufBuf () e6
    left
    intro cfg
    refine ⟨e', ?_⟩
    simp [decode, commonware_codec.codec.Decode.decode_cfg.default,
      commonware_codec.buf.Input.Blanket, core.convert.IntoFrom.into,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg,
      CommonwareModels.MutBuf.chunk, CommonwareModels.MutBuf.remaining,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.chunk,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.remaining,
      CommonwareModels.SliceBuf.chunk, CommonwareModels.SliceBuf.remaining, hdec, hi, hgt',
      core.result.Result.Insts.CoreOpsTry.branch, hcopy, hle, hvec, CommonwareModels.Bytes.as_ref, hpre', h2,
      h4, h6, he', core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  have hacc : ∀ cfg, decode ext bytes cfg = (do
      let r ← loop ext cfg (buffer pre) val3 0#usize
      match r with
      | .Ok block => ok (if i.val = bytes.val.length then .Ok block
          else .Err (.ExtraData (Slice.len (bytes.drop i))))
      | .Err e => ok (.Err e)) := by
    intro cfg
    simp [decode, commonware_codec.codec.Decode.decode_cfg.default,
      commonware_codec.buf.Input.Blanket, core.convert.IntoFrom.into,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      consensus.block.Block.Insts.Commonware_codecCodecReadEncodingRule.read_cfg,
      CommonwareModels.MutBuf.chunk, CommonwareModels.MutBuf.remaining,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.chunk,
      commonware_codec.buf.Copying.Insts.BytesBufBuf_implBuf.remaining,
      CommonwareModels.SliceBuf.chunk, CommonwareModels.SliceBuf.remaining, hdec, hi, hgt',
      core.result.Result.Insts.CoreOpsTry.branch, hcopy, hle, hvec, CommonwareModels.Bytes.as_ref,
      hpre', h2, h4, h6]
    simp only [loop]
    congr 1
    funext x
    cases x
    · by_cases hc : i.val = bytes.val.length
      · simp [hc]
      · have hlt : i.val < bytes.val.length := by omega
        simp [hc, hlt]
    · simp
  by_cases hfull : i.val = bytes.val.length
  · have hpb : pre = bytes := by rw [Slice.eq_iff, hpre, hfull]; simp
    subst hpb
    rcases loop_spec R (buffer pre) _ val3 0#usize rfl (by simp) with ⟨e, hE⟩ | hF
    · left
      intro cfg
      exact ⟨e, by rw [hacc, hE]; simp⟩
    · right
      intro cfg
      obtain ⟨r, hr⟩ := loop_returns R (buffer pre) val3 0#usize (by simp) cfg
      rw [hacc, ← hF, hr]
      cases r <;> simp [hfull]
  · left
    intro cfg
    obtain ⟨r, hr⟩ := loop_returns R (buffer pre) val3 0#usize (by simp) cfg
    rw [hacc, hr]
    rcases r with block | e
    · exact ⟨.ExtraData (Slice.len (bytes.drop i)), by simp [hfull]⟩
    · exact ⟨e, by simp⟩

/-- The block that `Block::read_cfg` returns for the input `bytes`, which `decode_sealed` reads
as `blk`: it wraps `blk`, and its cache holds the input. -/
abbrev readBlock (blk : Sealed) (bytes : Slice U8) : consensus.block.Block :=
  ⟨wrap blk, some (buffer bytes)⟩

/-- Whether a read returned a block. -/
def isOk (res : core.result.Result consensus.block.Block CommonwareModels.CodecError) : Bool :=
  match res with
  | .Ok _ => true
  | .Err _ => false

/-- What `Decode::decode_cfg` computes for `Block` under two rules. Either the reader rejects the
input under both, or `decode_sealed` reads an execution block `blk` from it, with timestamp `ts`,
which encodes to `v`. Then the reader returns the block that wraps `blk` and caches the input
(`readBlock`), under a rule exactly when the block is valid (`t`) and not both: the rule requires
the canonical encoding of the block, and `v` is not the input. -/
theorem decode_full {ext : Externals} (R : Returns ext) (bytes : Slice U8)
    (cfg cfg' : consensus.block.EncodingRule) :
    (∃ e e', decode ext bytes cfg = ok (.Err e) ∧ decode ext bytes cfg' = ok (.Err e')) ∨
    (∃ blk th ts v t e e',
      ext.block_sealed_SealedBlock_header blk = ok th ∧
      ext.header_BlockHeaderTempoHeader_timestamp th = ok ts ∧
      ext.encode_encode blk = ok v ∧
      decode ext bytes cfg = ok (if t && !(req cfg ts && decide (v.slice ≠ bytes))
        then .Ok (readBlock blk bytes) else .Err e) ∧
      decode ext bytes cfg' = ok (if t && !(req cfg' ts && decide (v.slice ≠ bytes))
        then .Ok (readBlock blk bytes) else .Err e')) := by
  rcases decode_spec R bytes with hrej | hacc
  · obtain ⟨e, he⟩ := hrej cfg
    obtain ⟨e', he'⟩ := hrej cfg'
    exact Or.inl ⟨e, e', he, he'⟩
  rcases finish_spec R (buffer bytes) cfg cfg' with
    ⟨e, he, he'⟩ | ⟨blk, th, ts, v, BI, hth, hts, hv, hc, hc'⟩
  · exact Or.inl ⟨e, e, by rw [hacc, he], by rw [hacc, he']⟩
  right
  unfold Finishes at hc hc'
  simp only [deref_buffer] at hc hc'
  obtain ⟨res, hres, hw⟩ := tail_ok R BI blk (buffer bytes)
  have key : ∀ c, ((req c ts && decide (v.slice ≠ bytes)) = true →
        finish ext c (buffer bytes) = ok (.Err notCanonical)) ∧
      ((req c ts && decide (v.slice ≠ bytes)) = false →
        finish ext c (buffer bytes) = tail BI ext blk (buffer bytes)) →
      ∃ e, decode ext bytes c = ok (if isOk res && !(req c ts && decide (v.slice ≠ bytes))
        then .Ok (readBlock blk bytes) else .Err e) := by
    intro c hcc
    cases hA : (req c ts && decide (v.slice ≠ bytes))
    · rw [hacc, hcc.2 hA, hres]
      rcases res with block | e
      · obtain rfl := hw block rfl
        exact ⟨notCanonical, by simp [isOk]⟩
      · exact ⟨e, by simp [isOk]⟩
    · rw [hacc, hcc.1 hA]
      exact ⟨notCanonical, by simp⟩
  obtain ⟨e, h1⟩ := key cfg hc
  obtain ⟨e', h2⟩ := key cfg' hc'
  exact ⟨blk, th, ts, v, isOk res, e, e', hth, hts, hv, h1, h2⟩

end tempo_consensus.proofs.read
