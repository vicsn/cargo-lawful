module

public import LawfulCheck.Auto

/-! # Tests of `lawful_auto` -/

open Aeneas Aeneas.Std Result

namespace AutoTest

/-- A goal in the form `∃ v, f = ok v ∧ P v`, closed by stepping through the addition. -/
example (c : Usize) (h : c.val ≤ 65536) : ∃ c1, c + 1#usize = ok c1 ∧ c1.val = c.val + 1 := by
  lawful_auto

/-- A pure goal. -/
example {α : Sort _} {c : Prop} [Decidable c] (hc : c) (t e : α) : ite c t e = t := by
  lawful_auto

/-- A model of a Rust function without a spec, unfolded where `step*` stops. -/
example (s : Slice U8) (h : 1 ≤ s.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 1#usize } s = ok (s.drop 1#usize) := by
  lawful_auto

/-- `get_unchecked` steps with a spec of the Aeneas library that is a theorem, not an axiom. -/
public theorem get_unchecked_returns (s : Slice U8) (h : 0 < s.length) :
    ∃ v, core.slice.Slice.get_unchecked (core.slice.index.SliceIndexUsizeSlice U8) s 0#usize = ok v := by
  lawful_auto

/-- info: 'AutoTest.get_unchecked_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms get_unchecked_returns

/-- A trait implementation whose method the trait law assumes to return. -/
structure Ext where
  f : Nat → Result Nat

/-- The hypothesis of `lawful%` that `f` returns, as a spec, lets `step*` step over the call. -/
example (e : Ext) (h : ∀ x, e.f x ⦃ _ => True ⦄) (x : Nat) :
    (do let _ ← e.f x; ok true : Result Bool) = ok true := by
  lawful_auto

/-- A program that panics fails `lawful_auto`. -/
example : ¬ (∃ v, (fail .panic : Result Nat) = ok v) := by
  simp

end AutoTest
