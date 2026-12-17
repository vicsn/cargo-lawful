module

public import Aeneas

/-! # Programs that return

Lemmas that turn a postcondition of an extracted program into the value it returns. Checked;
nothing here is trusted. -/

@[expose] public section

namespace LawfulCheck
open Aeneas Aeneas.Std

/-- A program that satisfies `r = v` returns `ok v`. -/
theorem ok_of_spec {α : Type _} {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = .ok v := by
  cases m <;> simp_all

/-- A program that satisfies `P` returns a value that satisfies `P`. -/
theorem exists_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all

/-- A program returns exactly when it satisfies the postcondition `True`: the form of the
hypotheses of `claim%` and `lawful%`. -/
theorem exists_ok_iff_spec {α : Type _} (m : Result α) : (∃ v, m = .ok v) ↔ m ⦃ _ => True ⦄ := by
  cases m <;> simp

/-- A program that satisfies `r = true` returns `ok true`. -/
theorem ok_true {m : Result Bool} (h : m ⦃ r => r = true ⦄) : m = .ok true :=
  ok_of_spec h

end LawfulCheck
