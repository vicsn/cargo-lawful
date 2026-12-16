module

public import TempoBlockEncoding.Parse

/-! # Alloy's `Header::decode` computes `parse`

`decode_spec` proves that the extracted `alloy_rlp::Header::decode` (alloy-rlp 0.3.16) returns on
every input and agrees with the grammar function `parse`: it accepts exactly when `parse` does,
returns the header `parse` reads and leaves the input after that header. The steps it rests on are
the big-endian arithmetic of `static_left_pad` and `u64::from_be_bytes` (`static_left_pad_spec`),
the long form shared by strings and lists (`long_tail`) and one lemma per range of the first byte.
Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace tempo_consensus.proofs.header

open tempo_consensus tempo_consensus.proofs

/-! ## Big-endian values -/

/-- The little-endian value of a list of bytes. -/
def leNat : List Byte → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

/-- The value of `fromLEBytes` is the little-endian value of its bytes. -/
theorem fromLEBytes_toNat (l : List Byte) : (BitVec.fromLEBytes l).toNat = leNat l := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leNat]
  | cons b l ih =>
    have hc := (BitVec.fromLEBytes l).isLt
    have ha := b.isLt
    rw [ih] at hc
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, ih,
      leNat, List.length_cons]
    have h1 : b.toNat % 2 ^ (8 * (l.length + 1)) = b.toNat := by
      apply Nat.mod_eq_of_lt
      calc b.toNat < 2 ^ 8 := ha
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : leNat l % 2 ^ (8 * (l.length + 1)) = leNat l := by
      apply Nat.mod_eq_of_lt
      calc leNat l < 2 ^ (8 * l.length) := hc
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : leNat l <<< 8 % 2 ^ (8 * (l.length + 1)) = leNat l <<< 8 := by
      apply Nat.mod_eq_of_lt
      rw [Nat.shiftLeft_eq, Nat.mul_add, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hc (by norm_num)
    rw [h1, h2, h3, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
    omega

/-- Appending a byte adds it at the next power of 256. -/
theorem leNat_append_single (l : List Byte) (b : Byte) :
    leNat (l ++ [b]) = leNat l + 256 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [leNat]
  | cons c l ih => simp only [List.cons_append, leNat, ih, List.length_cons, pow_succ]; ring

/-- Appending a byte shifts the big-endian value by one byte. -/
theorem beNat_append_single (l : List U8) (b : U8) : beNat (l ++ [b]) = beNat l * 256 + b.val := by
  simp [beNat, List.foldl_append]

/-- The little-endian value of the reversed bytes is the big-endian value. -/
theorem leNat_reverse (l : List U8) : leNat (l.map U8.bv).reverse = beNat l := by
  induction l using List.reverseRecOn with
  | nil => simp [leNat, beNat]
  | append_singleton l b ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, leNat, ih, beNat_append_single,
      U8.bv_toNat]
    ring

/-- `u64::from_be_bytes` returns the big-endian value of its bytes. -/
theorem from_be_bytes_val (a : Array U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = beNat a.val := by
  simp only [core.num.U64.from_be_bytes, BitVec.fromBEBytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_toNat, ← List.map_reverse]
  rw [List.map_reverse, leNat_reverse]

/-- Leading zeros do not change the big-endian value. -/
theorem beNat_replicate_append (n : Nat) (l : List U8) :
    beNat (List.replicate n 0#u8 ++ l) = beNat l := by
  have : ∀ n, List.foldl (fun acc (b : U8) => acc * 256 + b.val) 0 (List.replicate n 0#u8) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, List.foldl_cons]; simpa using ih
  simp only [beNat, List.foldl_append, this]

/-! ## Steps of the program -/

/-- A program that satisfies a postcondition returns a value that satisfies it. -/
theorem spec_exists {α : Type} {f : Result α} {P : α → Prop} (h : f ⦃ P ⦄) :
    ∃ x, f = ok x ∧ P x := by
  cases f <;> simp_all

/-- An `if` whose condition holds. -/
theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (hc : c) (t e : α) : ite c t e = t := by
  simp [hc]

/-- An `if` whose condition fails. -/
theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (hc : ¬ c) (t e : α) : ite c t e = e := by
  simp [hc]

/-- `static_left_pad::<8>` on one to eight bytes: `Ok` of an array whose `u64` value is that of the
bytes when the first byte is not zero, and `Err` when it is. -/
theorem static_left_pad_cases (data : Slice U8) (h1 : 0 < data.length) (h8 : data.length ≤ 8) :
    alloy_rlp.decode.static_left_pad 8#usize data ⦃ r =>
      (∀ a, r = .Ok a → (data.val.headD 0#u8).val ≠ 0 ∧
        (core.num.U64.from_be_bytes a).val = beNat data.val) ∧
      (∀ e, r = .Err e → (data.val.headD 0#u8).val = 0) ⦄ := by
  obtain ⟨x, xs, hx⟩ : ∃ x xs, data.val = x :: xs := by
    cases h : data.val with
    | nil => simp [Slice.length, h] at h1
    | cons x xs => exact ⟨x, xs, rfl⟩
  unfold alloy_rlp.decode.static_left_pad
  step*
  · simp only [hx, List.headD_cons]
    simp only [hx, List.getElem_cons_zero] at i1_post
    simp_all
  simp only [CommonwareModels.Slice.get_unchecked_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice]
  have hs : s.length = 8 := by simp_all [Slice.length]
  have hi3 : i3 ≤ s.length := by scalar_tac
  have hlen : (s.drop i3).len = data.len := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, Slice.length, Slice.getElem!_val_drop, List.length_drop]
    simp only [Slice.length] at hs
    scalar_tac
  have hset : ((s.val.setSlice! i3.val data.val)) = List.replicate i3.val 0#u8 ++ data.val := by
    have hsv : s.val = List.replicate 8 0#u8 := by simp_all
    have hdl : data.val.length = data.len.val := by simp []
    simp only [List.setSlice!, hsv, List.take_replicate, List.length_replicate, List.drop_replicate]
    have e1 : min i3.val 8 = i3.val := by omega
    have e2 : min data.val.length (8 - i3.val) = data.val.length := by omega
    have e3 : 8 - (i3.val + data.val.length) = 0 := by omega
    simp [e1, e2, e3]
  have hhead : ¬ ((data.val.headD 0#u8).val = 0) := by
    simp only [hx, List.getElem_cons_zero] at i1_post
    simp only [hx, List.headD_cons]
    subst i1_post
    intro h
    have : i1 = 0#u8 := by scalar_tac
    contradiction
  simp only [hi3, ↓reduceIte, bind_ok]
  simp [hlen]
  refine ⟨by simpa using hhead, ?_⟩
  rw [from_be_bytes_val, to_slice_mut_back_post, Array.from_slice_val]
  · simp [hset, beNat_replicate_append]
  · simp only [Slice.length] at hs
    simp [hset]
    scalar_tac

/-- `static_left_pad_cases` as the two outcomes `decode` matches on. -/
@[local step]
theorem static_left_pad_spec (data : Slice U8) (h1 : 0 < data.val.length)
    (h8 : data.val.length ≤ 8) :
    alloy_rlp.decode.static_left_pad 8#usize data ⦃ r =>
      ((data.val.headD 0#u8).val ≠ 0 →
        ∃ a, r = .Ok a ∧ (core.num.U64.from_be_bytes a).val = beNat data.val) ∧
      ((data.val.headD 0#u8).val = 0 → ∃ e, r = .Err e) ⦄ := by
  apply WP.spec_mono (static_left_pad_cases data h1 h8)
  intro r ⟨hok, herr⟩
  cases r with
  | Ok a => exact ⟨fun _ => ⟨a, rfl, (hok a rfl).2⟩, fun h => absurd h (hok a rfl).1⟩
  | Err e => exact ⟨fun h => absurd (herr e rfl) h, fun _ => ⟨e, rfl⟩⟩

/-- `get_next_byte` on a nonempty slice returns its first byte. -/
theorem get_next_byte_cons (buf : Slice U8) (b : U8) (rest : List U8) (h : buf.val = b :: rest) :
    alloy_rlp.header.get_next_byte buf = ok (.Ok b) := by
  simp [alloy_rlp.header.get_next_byte, core.slice.Slice.is_empty, CommonwareModels.Slice.get_unchecked,
    Slice.length, h]
  obtain ⟨x, hx, hxv⟩ := spec_exists (Slice.index_usize_spec buf 0#usize (by simp [h]))
  simp only [h] at hxv
  simp [hx, hxv]

/-- `get_next_byte` on an empty slice returns `InputTooShort`. -/
theorem get_next_byte_nil (buf : Slice U8) (h : buf.val = []) :
    alloy_rlp.header.get_next_byte buf = ok (.Err .InputTooShort) := by
  simp [alloy_rlp.header.get_next_byte, core.slice.Slice.is_empty, Slice.length, h]

/-- `get_next_byte` returns the first byte, or `InputTooShort`. -/
@[local step]
theorem get_next_byte_spec (buf : Slice U8) :
    alloy_rlp.header.get_next_byte buf ⦃ r => r = match buf.val with
      | [] => .Err .InputTooShort
      | b :: _ => .Ok b ⦄ := by
  cases h : buf.val with
  | nil => simp [get_next_byte_nil buf h]
  | cons b rest => simp [get_next_byte_cons buf b rest h]

/-- `remaining` of a slice is its length. -/
theorem remaining_eq (s : Slice U8) :
    CommonwareModels.MutBuf.remaining Shared0SliceU8.Insts.BytesBufBuf_implBuf s =
      ok (Slice.len s) := rfl

/-- `remaining` of a slice is its length. -/
@[step]
theorem remaining_spec (s : Slice U8) :
    CommonwareModels.MutBuf.remaining Shared0SliceU8.Insts.BytesBufBuf_implBuf s
      ⦃ r => r.val = s.val.length ⦄ := by
  simp [remaining_eq]

/-- `advance` within the slice drops that many bytes. -/
@[step]
theorem advance_spec (s : Slice U8) (n : Usize) (h : n.val ≤ s.val.length) :
    CommonwareModels.SliceBuf.advance s n ⦃ s' => s'.val = s.val.drop n.val ⦄ := by
  simp only [CommonwareModels.SliceBuf.advance]
  have : ¬ Slice.len s < n := by scalar_tac
  simp [this]

/-- `get_unchecked(..e)` within the slice is its first `e` bytes. -/
@[local step]
theorem get_unchecked_range_to_spec (s : Slice U8) (e : Usize) (h : e.val ≤ s.val.length) :
    CommonwareModels.Slice.get_unchecked (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := e }
      ⦃ r => r.val = s.val.take e.val ⦄ := by
  simp only [CommonwareModels.Slice.get_unchecked,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  have : e ≤ s.length := by simpa using h
  simp [this, List.slice]

/-- `unwrap_unchecked` of `Some`. -/
@[local step]
theorem unwrap_unchecked_spec {T : Type} (o : Option T) (h : o.isSome) :
    CommonwareModels.Option.unwrap_unchecked o ⦃ x => o = some x ⦄ := by
  cases o <;> simp_all [CommonwareModels.Option.unwrap_unchecked]

/-- `usize::try_from(u64)`: `Ok` of the same value when it fits, `Err` otherwise. -/
@[local step]
theorem try_from_spec (x : U64) :
    CommonwareModels.TryFromU64Usize.try_from x ⦃ r =>
      (x.val ≤ Usize.max → ∃ y : Usize, r = .Ok y ∧ y.val = x.val) ∧ (Usize.max < x.val → r = .Err ()) ⦄ := by
  simp only [CommonwareModels.TryFromU64Usize.try_from, core.num.tryFromUScalar, UScalar.max_USize_eq]
  split
  · simp only [WP.spec_ok]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun h => by omega⟩
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    scalar_tac
  · simp only [WP.spec_ok]
    exact ⟨fun h => by omega, fun _ => trivial⟩

/-- `checked_sub` without underflow. -/
theorem checked_sub_eq (x y : U8) (h : y.val ≤ x.val) :
    ∃ z : U8, U8.checked_sub x y = some z ∧ z.val = x.val - y.val := by
  have := U8.checked_sub_bv_spec x y
  split at this
  · exact ⟨_, ‹_›, this.2.1⟩
  · omega

/-- The first byte of a nonempty prefix is the first byte of the list. -/
theorem headD_take (l : List U8) (k : Nat) (hk : 0 < k) : (l.take k).headD 0#u8 = l.headD 0#u8 := by
  cases l with
  | nil => simp
  | cons x xs => cases k with
    | zero => omega
    | succ k => simp

/-- `?` on `Ok` continues. -/
theorem branch_ok_eq {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl

/-- `?` on `Err` breaks. -/
theorem branch_err_eq {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl

/-- An assertion that holds. -/
theorem massert_pos (c : Prop) [Decidable c] (h : c) : massert c = ok () := by simp [massert, h]

/-- A pure step. -/
theorem lift_eq {α : Type} (x : α) : lift x = ok x := rfl

/-- The value of `EMPTY_STRING_CODE`. -/
theorem empty_string_code : alloy_rlp.EMPTY_STRING_CODE = 128#u8 := by
  unfold alloy_rlp.EMPTY_STRING_CODE; rfl

/-- The value of `EMPTY_LIST_CODE`. -/
theorem empty_list_code : alloy_rlp.EMPTY_LIST_CODE = 192#u8 := by
  unfold alloy_rlp.EMPTY_LIST_CODE; rfl

/-- Decides a comparison of scalars from linear facts about their values in the context. -/
local macro "header_vt" : tactic => `(tactic| first
  | omega
  | (simp only [UScalar.lt_equiv, UScalar.le_equiv, UScalar.eq_equiv, ge_iff_le, gt_iff_lt, ne_eq,
      UScalar.ofNatCore_val_eq, U8.ofNatCore_val_eq, Usize.ofNatCore_val_eq, Slice.len_val,
      U8.cast_Usize_val_eq] at *
     omega))

/-- Decides the assertions and branches on the first byte, and the remaining length. -/
local macro "decide_ifs" : tactic => `(tactic| simp (disch := header_vt) only [massert, decide_eq_true,
  decide_eq_false, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, ↓ite_pos', ↓ite_neg',
  ↓reduceIte, bind_tc_ok, bind_ok, remaining_eq, empty_string_code, empty_list_code])

/-- Decides the assertions and branches on the first byte, leaving what reads a long length
untouched so that it matches `long_tail`. -/
local macro "decide_head" : tactic => `(tactic| simp (disch := header_vt) only [↓massert_pos, massert_True, decide_eq_true,
  decide_eq_false, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, ↓ite_pos', ↓ite_neg',
  ↓reduceIte, bind_tc_ok, bind_ok, empty_string_code, empty_list_code])

/-! ## The ranges of the first byte -/

/-- A byte below `0x80` is its own encoding: one byte of payload and no header. -/
theorem decode_single (buf : Slice U8) (b : U8) (rest : List U8) (h : buf.val = b :: rest)
    (hb : b.val < 0x80) :
    alloy_rlp.header.Header.decode buf = ok (.Ok { list := false, payload_length := 1#usize }, buf) := by
  unfold alloy_rlp.header.Header.decode
  have hl : buf.val.length = rest.length + 1 := by simp [h]
  simp only [get_next_byte_cons buf b rest h, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  decide_ifs

/-- A short string (`0x80..=0xb7`). -/
theorem decode_short (buf : Slice U8) (b : U8) (rest : List U8) (h : buf.val = b :: rest)
    (hb1 : 0x80 ≤ b.val) (hb2 : b.val < 0xb8) :
    alloy_rlp.header.Header.decode buf ⦃ p =>
      match p.1 with
      | .Ok h => ∃ k, parse buf.val = some (h.list, h.payload_length.val, k) ∧ p.2.val = buf.val.drop k
      | .Err _ => parse buf.val = none ⦄ := by
  have hpb : parse buf.val = if rest.length < b.val - 0x80 then none
      else if b.val - 0x80 = 1 ∧ (rest.headD 0#u8).val < 0x80 then none
      else some (false, b.val - 0x80, 1) := by
    rw [h]; simp only [parse]
    rw [ite_neg' (by omega), ite_pos' (by omega)]
  rw [hpb]
  clear hpb
  unfold alloy_rlp.header.Header.decode
  have hl : buf.val.length = rest.length + 1 := by simp [h]
  simp only [get_next_byte_cons buf b rest h, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  decide_ifs
  step*
  · rw [r1_post]
    have hb1v : buf1.val = rest := by rw [buf1_post, h]; rfl
    have hb1l : buf1.val.length = rest.length := by rw [hb1v]
    have hp : payload_length.val = 1 := by rw [‹payload_length = 1#usize›]; rfl
    have hbv : b.val = 129 := by
      rw [payload_length_post, U8.cast_Usize_val_eq] at hp
      omega
    clear r1_post
    simp only [hb1v]
    cases hr : rest with
    | nil =>
      clear hb1l
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok,
        bind_ok, WP.spec_ok]
      simp [hbv]
    | cons c rest' =>
      simp only [hr, List.length_cons] at hb1l
      simp only [bind_ok]
      by_cases hc : c.val < 128
      · rw [ite_pos' (by header_vt)]
        simp [WP.spec_ok, hbv, hc]
      · rw [ite_neg' (by header_vt), ite_neg' (by header_vt)]
        simp only [WP.spec_ok]
        refine ⟨1, ?_, ?_⟩
        · simp [hbv, hc]
        · simp [hb1v, h]
  · have hp : payload_length.val = b.val - 128 := by scalar_tac
    have hb1v : buf1.val.length = rest.length := by rw [buf1_post, h]; rfl
    rw [ite_pos' (by header_vt)]
  · have hp : payload_length.val = b.val - 128 := by scalar_tac
    have hb1v : buf1.val.length = rest.length := by rw [buf1_post, h]; rfl
    refine ⟨1, ?_, by simp [buf1_post, h]⟩
    rw [ite_neg' (by header_vt), ite_neg' (by header_vt)]
    simp [hp]

/-- A short list (`0xc0..=0xf7`). -/
theorem decode_list (buf : Slice U8) (b : U8) (rest : List U8) (h : buf.val = b :: rest)
    (hb1 : 0xc0 ≤ b.val) (hb2 : b.val < 0xf8) :
    alloy_rlp.header.Header.decode buf ⦃ p =>
      match p.1 with
      | .Ok h => ∃ k, parse buf.val = some (h.list, h.payload_length.val, k) ∧ p.2.val = buf.val.drop k
      | .Err _ => parse buf.val = none ⦄ := by
  have hpb : parse buf.val = if rest.length < b.val - 0xc0 then none else some (true, b.val - 0xc0, 1) := by
    rw [h]; simp only [parse]
    rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_pos' (by omega)]
  rw [hpb]
  clear hpb
  unfold alloy_rlp.header.Header.decode
  have hl : buf.val.length = rest.length + 1 := by simp [h]
  simp only [get_next_byte_cons buf b rest h, bind_ok, branch_ok_eq]
  decide_ifs
  step*
  · have hp : payload_length.val = b.val - 192 := by scalar_tac
    have hb1v : buf1.val.length = rest.length := by rw [buf1_post, h]; rfl
    rw [ite_pos' (by header_vt)]
  · have hp : payload_length.val = b.val - 192 := by scalar_tac
    have hb1v : buf1.val.length = rest.length := by rw [buf1_post, h]; rfl
    refine ⟨1, ?_, by simp [buf1_post, h]⟩
    rw [ite_neg' (by header_vt)]
    simp [hp]

/-- What a long string or list does after reading its first byte: reads a length of `kk` bytes
from `buf1` and checks it, as `long` does. -/
theorem long_tail (x : U8) (rest : List U8) (lst : Bool) (buf1 : Slice U8) (kk : Usize)
    (hb1v : buf1.val = rest) (hk1 : 0 < kk.val) (hk8 : kk.val ≤ 8) :
    ((if Slice.len buf1 < kk
    then
      ok (core.result.Result.Err
        alloy_rlp.error.Error.InputTooShort, buf1)
    else do
      let len ←
        CommonwareModels.Slice.get_unchecked
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
          buf1 ({ «end» := kk } : core.ops.range.RangeTo Usize)
      let buf2 ←
        CommonwareModels.SliceBuf.advance buf1 kk
      let r1 ← alloy_rlp.decode.static_left_pad 8#usize len
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let len1 ← lift (core.num.U64.from_be_bytes val1)
        let r2 ← CommonwareModels.TryFromU64Usize.try_from len1
        let r3 ←
          core.result.Result.map_err
            alloy_rlp.header.Header.decode.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError
            r2 ()
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          if val2 < 56#usize
          then
            ok (core.result.Result.Err
              alloy_rlp.error.Error.NonCanonicalSize, buf2)
          else
            let i2 ←
              CommonwareModels.MutBuf.remaining
                Shared0SliceU8.Insts.BytesBufBuf_implBuf buf2
            if i2 < val2
            then
              ok (core.result.Result.Err
                alloy_rlp.error.Error.InputTooShort, buf2)
            else
              ok (core.result.Result.Ok
                { list := lst, payload_length := val2 },
                buf2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              alloy_rlp.header.Header (core.convert.FromSame
              alloy_rlp.error.Error) residual
          ok (r4, buf2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            alloy_rlp.header.Header (core.convert.FromSame
            alloy_rlp.error.Error) residual
        ok (r2, buf2)) : Result ((core.result.Result alloy_rlp.header.Header alloy_rlp.error.Error) ×
          (Slice U8))) ⦃ p =>
      match p.1 with
      | .Ok h => ∃ k, long lst kk.val rest = some (h.list, h.payload_length.val, k) ∧
          p.2.val = List.drop k (x :: rest)
      | .Err _ => long lst kk.val rest = none ⦄ := by
  have hlong : long lst kk.val rest = if rest.length < kk.val then none
      else if (rest.headD 0#u8).val = 0 then none
      else if beNat (rest.take kk.val) < 56 ∨ Usize.max < beNat (rest.take kk.val) ∨
        rest.length - kk.val < beNat (rest.take kk.val) then none
      else some (lst, beNat (rest.take kk.val), 1 + kk.val) := rfl
  rw [hlong]
  clear hlong
  have hbl : buf1.val.length = rest.length := by rw [hb1v]
  by_cases hlt : rest.length < kk.val
  · rw [ite_pos' (by header_vt)]
    simp only [WP.spec_ok]
    rw [ite_pos' hlt]
  rw [ite_neg' (by header_vt)]
  simp only [ite_neg' hlt]
  obtain ⟨len, hlen_eq, hlenv⟩ := spec_exists (get_unchecked_range_to_spec buf1 kk (by rw [hb1v]; omega))
  obtain ⟨buf2, hbuf2_eq, hb2v⟩ := spec_exists (advance_spec buf1 kk (by rw [hb1v]; omega))
  rw [hb1v] at hlenv hb2v
  simp only [hlen_eq, hbuf2_eq, bind_ok]
  have hll : len.val.length = kk.val := by rw [hlenv]; simp; omega
  obtain ⟨r1, hr1_eq, hr1⟩ := spec_exists (static_left_pad_spec len (by omega) (by omega))
  rw [hlenv, headD_take _ _ hk1] at hr1
  simp only [hr1_eq, bind_ok]
  by_cases hz : (rest.headD 0#u8).val = 0
  · obtain ⟨e, he⟩ := hr1.2 hz
    subst he
    simp only [branch_err_eq, bind_tc_ok, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp only [WP.spec_ok]
    rw [ite_pos' hz]
  simp only [ite_neg' hz]
  obtain ⟨a, ha, hav⟩ := hr1.1 hz
  subst ha
  simp only [branch_ok_eq, bind_ok, lift_eq]
  obtain ⟨r2, hr2_eq, hr2⟩ := spec_exists (try_from_spec (core.num.U64.from_be_bytes a))
  simp only [hr2_eq, bind_ok]
  rw [hav] at hr2
  by_cases hmax : beNat (List.take kk.val rest) ≤ Usize.max
  · obtain ⟨y, hy, hyv⟩ := hr2.1 hmax
    subst hy
    simp only [core.result.Result.map_err_ok, branch_ok_eq, bind_ok]
    by_cases h56 : y.val < 56
    · rw [ite_pos' (by header_vt)]
      simp only [WP.spec_ok]
      rw [ite_pos' (by omega)]
    rw [ite_neg' (by header_vt)]
    simp only [remaining_eq, bind_ok]
    have hb2l : buf2.val.length = rest.length - kk.val := by rw [hb2v]; simp
    by_cases hshort : rest.length - kk.val < y.val
    · rw [ite_pos' (by header_vt)]
      simp only [WP.spec_ok]
      rw [ite_pos' (by omega)]
    rw [ite_neg' (by header_vt)]
    simp only [WP.spec_ok]
    refine ⟨1 + kk.val, ?_, ?_⟩
    · rw [ite_neg' (by omega), hyv]
    · rw [hb2v, Nat.add_comm]; rfl
  · have hr2e := hr2.2 (by omega)
    subst hr2e
    simp only [core.result.Result.map_err_err, branch_err_eq, bind_tc_ok, bind_ok,
      alloy_rlp.header.Header.decode.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
      alloy_rlp.header.Header.decode.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp only [WP.spec_ok]
    rw [ite_pos' (by omega)]

/-- A long string (`0xb8..=0xbf`). -/
theorem decode_long_string (buf : Slice U8) (b : U8) (rest : List U8) (h : buf.val = b :: rest)
    (hb1 : 0xb8 ≤ b.val) (hb2 : b.val < 0xc0) :
    alloy_rlp.header.Header.decode buf ⦃ p =>
      match p.1 with
      | .Ok h => ∃ k, parse buf.val = some (h.list, h.payload_length.val, k) ∧ p.2.val = buf.val.drop k
      | .Err _ => parse buf.val = none ⦄ := by
  have hpb : parse buf.val = long false (b.val - 0xb7) rest := by
    rw [h]; simp only [parse]
    rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' (by omega)]
  rw [hpb, h]
  clear hpb
  unfold alloy_rlp.header.Header.decode
  have hl : buf.val.length = rest.length + 1 := by simp [h]
  simp only [get_next_byte_cons buf b rest h, bind_ok, branch_ok_eq]
  decide_head
  obtain ⟨buf1, hbuf1, hb1v⟩ := spec_exists (advance_spec buf 1#usize (by simp; omega))
  obtain ⟨z, hz, hzv⟩ := checked_sub_eq b 183#u8 (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at hzv
  simp only [hbuf1, hz, lift_eq (some z), lift_eq (UScalar.cast .Usize z), bind_ok,
    CommonwareModels.Option.unwrap_unchecked]
  have hzc : (UScalar.cast .Usize z).val = z.val := U8.cast_Usize_val_eq z
  generalize UScalar.cast .Usize z = kk at hzc ⊢
  decide_head
  rw [h] at hb1v
  simp only [UScalar.ofNatCore_val_eq, List.drop_succ_cons, List.drop_zero] at hb1v
  have hk : b.val - 183 = kk.val := by omega
  rw [hk]
  exact long_tail b rest false buf1 kk hb1v (by omega) (by omega)

/-- A long list (`0xf8..=0xff`). -/
theorem decode_long_list (buf : Slice U8) (b : U8) (rest : List U8) (h : buf.val = b :: rest)
    (hb1 : 0xf8 ≤ b.val) :
    alloy_rlp.header.Header.decode buf ⦃ p =>
      match p.1 with
      | .Ok h => ∃ k, parse buf.val = some (h.list, h.payload_length.val, k) ∧ p.2.val = buf.val.drop k
      | .Err _ => parse buf.val = none ⦄ := by
  have hb2 : b.val ≤ 255 := by scalar_tac
  have hpb : parse buf.val = long true (b.val - 0xf7) rest := by
    rw [h]; simp only [parse]
    rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]
  rw [hpb, h]
  clear hpb
  unfold alloy_rlp.header.Header.decode
  have hl : buf.val.length = rest.length + 1 := by simp [h]
  simp only [get_next_byte_cons buf b rest h, bind_ok, branch_ok_eq]
  decide_head
  obtain ⟨buf1, hbuf1, hb1v⟩ := spec_exists (advance_spec buf 1#usize (by simp; omega))
  obtain ⟨z, hz, hzv⟩ := checked_sub_eq b 247#u8 (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at hzv
  simp only [hbuf1, hz, lift_eq (some z), lift_eq (UScalar.cast .Usize z), bind_ok,
    CommonwareModels.Option.unwrap_unchecked]
  have hzc : (UScalar.cast .Usize z).val = z.val := U8.cast_Usize_val_eq z
  generalize UScalar.cast .Usize z = kk at hzc ⊢
  decide_head
  rw [h] at hb1v
  simp only [UScalar.ofNatCore_val_eq, List.drop_succ_cons, List.drop_zero] at hb1v
  have hk : b.val - 247 = kk.val := by omega
  rw [hk]
  exact long_tail b rest true buf1 kk hb1v (by omega) (by omega)

/-- The empty input. -/
theorem decode_nil (buf : Slice U8) (h : buf.val = []) :
    alloy_rlp.header.Header.decode buf ⦃ p =>
      match p.1 with
      | .Ok h => ∃ k, parse buf.val = some (h.list, h.payload_length.val, k) ∧ p.2.val = buf.val.drop k
      | .Err _ => parse buf.val = none ⦄ := by
  unfold alloy_rlp.header.Header.decode
  simp only [get_next_byte_nil buf h, bind_tc_ok, bind_ok, branch_err_eq,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp [WP.spec_ok, h, parse]

/-! ## The header -/

/-- Alloy's `Header::decode` returns, and computes `parse`: it accepts exactly when `parse` does,
returns its header and leaves the input after the header. -/
theorem decode_spec (buf : Slice U8) :
    alloy_rlp.header.Header.decode buf ⦃ p =>
      match p.1 with
      | .Ok h => ∃ k, parse buf.val = some (h.list, h.payload_length.val, k) ∧ p.2.val = buf.val.drop k
      | .Err _ => parse buf.val = none ⦄ := by
  cases h : buf.val with
  | nil => rw [← h]; exact decode_nil buf h
  | cons b rest =>
    rw [← h]
    by_cases h1 : b.val < 0x80
    · rw [decode_single buf b rest h h1]
      simp only [WP.spec_ok]
      exact ⟨0, by simp [h, parse, h1], by simp⟩
    by_cases h2 : b.val < 0xb8
    · exact decode_short buf b rest h (by omega) h2
    by_cases h3 : b.val < 0xc0
    · exact decode_long_string buf b rest h (by omega) h3
    by_cases h4 : b.val < 0xf8
    · exact decode_list buf b rest h (by omega) h4
    · exact decode_long_list buf b rest h (by omega)

end tempo_consensus.proofs.header
