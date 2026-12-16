module

public import TempoBlockEncoding.Header

/-! # Bounds of alloy-rlp's header decoding

From `decode_spec` (`Header.lean`): a header that `Header::decode` accepts and its payload lie
within the input, so `decode_bytes` returns and only advances, and `length_with_payload` does not
overflow. A header is read without advancing exactly when the input starts with a byte below
`0x80`. Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace tempo_consensus.proofs.alloy

open tempo_consensus tempo_consensus.proofs
  tempo_consensus.proofs.header

/-! ## Bounds of the header grammar -/

/-- The big-endian value of `l` is below `256 ^ l.length`. -/
theorem beNat_lt (l : List U8) : beNat l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [beNat]
  | append_singleton l b ih =>
    rw [beNat_append_single]
    have hb : b.val < 256 := by scalar_tac
    simp only [List.length_append, List.length_cons, List.length_nil, pow_succ]
    have : (beNat l + 1) * 256 ≤ 256 ^ l.length * 256 := Nat.mul_le_mul_right _ ih
    omega

/-- A long header: its length takes `kk` bytes after the first, and the payload fits. -/
theorem long_bound {lst b : Bool} {kk n k : Nat} {rest : List U8}
    (h : long lst kk rest = some (b, n, k)) :
    k = 1 + kk ∧ kk + n ≤ rest.length ∧ 56 ≤ n ∧ n < 256 ^ kk := by
  unfold long at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2 h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  have hl := beNat_lt (rest.take kk)
  rw [List.length_take, Nat.min_eq_left (by omega)] at hl
  exact ⟨rfl, by omega, by omega, hl⟩

/-- A header that `parse` reads and its payload lie within the input; a list has a header byte; and
the payload length takes at most the header's length bytes. -/
theorem parse_bound {l : List U8} {b : Bool} {n k : Nat} (h : parse l = some (b, n, k)) :
    k + n ≤ l.length ∧ (b = true → 1 ≤ k) ∧
      ((k = 0 ∧ n = 1) ∨ (1 ≤ k ∧ (n < 56 ∨ n < 256 ^ (k - 1)))) := by
  cases l with
  | nil => simp [parse] at h
  | cons x rest =>
    simp only [parse] at h
    simp only [List.length_cons]
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    split at h
    · split at h
      · cases h
      split at h
      · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨by omega, by simp, Or.inr ⟨le_refl _, Or.inl (by omega)⟩⟩
    split at h
    · obtain ⟨hk, h1, h2, h3⟩ := long_bound h
      refine ⟨by omega, fun _ => by omega, Or.inr ⟨by omega, Or.inr ?_⟩⟩
      rw [hk, Nat.add_sub_cancel_left]
      exact h3
    split at h
    · split at h
      · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨by omega, fun _ => le_refl _, Or.inr ⟨le_refl _, Or.inl (by omega)⟩⟩
    · obtain ⟨hk, h1, h2, h3⟩ := long_bound h
      refine ⟨by omega, fun _ => by omega, Or.inr ⟨by omega, Or.inr ?_⟩⟩
      rw [hk, Nat.add_sub_cancel_left]
      exact h3

/-! ## `length_of_length` -/

/-- The value of `leading_zeros` of a nonzero `usize`. -/
theorem leading_zeros_val (n : Usize) (h : n.val ≠ 0) :
    (core.num.Usize.leading_zeros n).val = System.Platform.numBits - Nat.log 2 n.val - 1 := by
  have e1 : (core.num.Usize.leading_zeros n).val = BitVec.leadingZeros n.bv % 2 ^ 32 := by
    simp only [core.num.Usize.leading_zeros]
    simp only [UScalar.val]
    simp
  have e2 : BitVec.leadingZeros n.bv = System.Platform.numBits - Nat.log 2 n.val - 1 := by
    unfold BitVec.leadingZeros
    have : n.bv ≠ 0 := by intro h'; apply h; simp [UScalar.val, h']
    simp only [this, ↓reduceIte]
    simp
  have hb := System.Platform.numBits_eq
  rw [e1, e2]
  apply Nat.mod_eq_of_lt
  rcases hb with hb | hb <;> rw [hb] <;> omega

/-- `length_of_length` of a payload length that takes at most `k - 1` bytes is at most `k`. -/
theorem length_of_length_spec (n : Usize) (k : Nat) (h : n.val < 56 ∨ n.val < 256 ^ (k - 1)) :
    alloy_rlp.encode.length_of_length n ⦃ r => r.val ≤ max 1 k ⦄ := by
  unfold alloy_rlp.encode.length_of_length
  split
  · simp
  · rename_i hn
    have hn' : 56 ≤ n.val := by scalar_tac
    have hlt : n.val < 2 ^ (8 * (k - 1)) := by
      rw [pow_mul]; norm_num; omega
    have hlog := Nat.log_lt_of_lt_pow (by omega) hlt
    have hlz := leading_zeros_val n (by omega)
    have hb := System.Platform.numBits_eq
    step*
    all_goals
      have hi : i.val = System.Platform.numBits := by
        rw [i_post, UScalar.cast_val_eq]
        simp [core.num.Usize.BITS]
      have hi4 : i4.val = i3.val := by
        rw [i4_post, UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        have : i3.val < 2 ^ 32 := by scalar_tac
        rcases hb with hb | hb <;> simp [hb] <;> scalar_tac
      rw [i3_post] at hi4
      rcases hb with hb | hb <;> rw [hb] at hi hlz <;> omega

/-! ## The operations -/


/-- `Header::decode` returns, accepts what `parse` accepts and leaves the input after the header. -/
theorem decode_ok (buf : Slice U8) : ∃ p, alloy_rlp.header.Header.decode buf = ok p ∧
    match p.1 with
    | .Ok h => ∃ k, parse buf.val = some (h.list, h.payload_length.val, k) ∧ p.2.val = buf.val.drop k
    | .Err _ => parse buf.val = none :=
  spec_exists (decode_spec buf)

/-- `Header::decode_bytes` returns, and a payload it returns and the rest after it lie within the
input. -/
theorem decode_bytes_spec (buf : Slice U8) (is_list : Bool) :
    alloy_rlp.header.Header.decode_bytes buf is_list ⦃ p =>
      ∀ payload, p.1 = .Ok payload → p.2.val.length + payload.val.length ≤ buf.val.length ⦄ := by
  obtain ⟨⟨r, rest⟩, hp, hpost⟩ := decode_ok buf
  unfold alloy_rlp.header.Header.decode_bytes
  simp only [hp, bind_ok]
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok hd =>
    obtain ⟨k, hparse, hrest⟩ := hpost
    obtain ⟨hA, -, -⟩ := parse_bound hparse
    have hrl : rest.val.length = buf.val.length - k := by simp only at hrest; rw [hrest]; simp
    have hle : hd.payload_length.val ≤ rest.val.length := by omega
    unfold alloy_rlp.header.advance_unchecked
    step*
    all_goals
      intro p hp'
      simp_all
      try omega

/-- `Header::decode_bytes` as a value. -/
theorem decode_bytes_ok (buf : Slice U8) (is_list : Bool) :
    ∃ r rest, alloy_rlp.header.Header.decode_bytes buf is_list = ok (r, rest) ∧
      ∀ payload, r = .Ok payload → rest.val.length + payload.val.length ≤ buf.val.length := by
  obtain ⟨⟨r, rest⟩, h, hp⟩ := spec_exists (decode_bytes_spec buf is_list)
  exact ⟨r, rest, h, hp⟩

/-- `length_with_payload` of a header that `parse` reads returns: the header's length and its
payload's do not overflow, since both lie within the input. -/
theorem length_with_payload_ok (bytes : Slice U8) (hd : alloy_rlp.header.Header) (k : Nat)
    (hparse : parse bytes.val = some (hd.list, hd.payload_length.val, k)) :
    ∃ i, alloy_rlp.header.Header.length_with_payload hd = ok i := by
  obtain ⟨hA, -, hC⟩ := parse_bound hparse
  have hlen := bytes.property
  have hmax : max 1 k + hd.payload_length.val ≤ Usize.max := by
    rcases hC with ⟨rfl, h1⟩ | ⟨h1, -⟩
    · have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
      omega
    · rw [Nat.max_eq_right h1]; omega
  have hk : hd.payload_length.val < 56 ∨ hd.payload_length.val < 256 ^ (k - 1) := by
    rcases hC with ⟨-, h⟩ | ⟨-, h⟩
    · left; omega
    · exact h
  have : alloy_rlp.header.Header.length_with_payload hd ⦃ _ => True ⦄ := by
    simp only [alloy_rlp.header.Header.length_with_payload, alloy_rlp.header.Header.length]
    step with length_of_length_spec hd.payload_length k hk as ⟨i, hiv⟩
    step*
  obtain ⟨i, hi, -⟩ := spec_exists this
  exact ⟨i, hi⟩

/-- `parse` reads a header of length zero exactly from a byte below `0x80`, which is a string. -/
theorem parse_zero {l : List U8} {b : Bool} {n k : Nat} (h : parse l = some (b, n, k)) :
    ∃ x rest, l = x :: rest ∧ (k = 0 ↔ x.val < 0x80) ∧ (x.val < 0x80 → b = false) := by
  cases l with
  | nil => simp [parse] at h
  | cons x rest =>
    refine ⟨x, rest, rfl, ?_⟩
    simp only [parse] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [*]
    rename_i hx
    have hk : 1 ≤ k := by
      split at h
      · split at h
        · cases h
        split at h
        · cases h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      split at h
      · have := (long_bound h).1; omega
      split at h
      · split at h
        · cases h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · have := (long_bound h).1; omega
    exact ⟨⟨fun h0 => by omega, fun h0 => absurd h0 hx⟩, fun h0 => absurd h0 hx⟩

end tempo_consensus.proofs.alloy
