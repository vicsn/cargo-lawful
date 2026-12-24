import LawfulCheck.Check
import LawfulCheck.Result

/-! # Tests of `#check_claims`

A claim whose trait implementation requires another gets the hypotheses of both, and a `holds`
theorem that assumes more than that fails the check.
-/

open Aeneas Aeneas.Std Result

namespace CheckTest

structure Parent (α : Type) where
  get : α → Result Bool

structure Child (α : Type) where
  parentInst : Parent α
  put : α → Result Unit

namespace good

def claim {α : Type} (C : Child α) (x : α) : Result Bool := do
  let _ ← C.parentInst.get x
  C.put x
  ok true

/-- The statement grants that the parent's `get` returns, then the child's `put`. -/
example : (claim% claim) = ∀ {α : Type} (C : Child α) (x : α),
    (∀ a, C.parentInst.get a ⦃ _ => True ⦄) → (∀ a, C.put a ⦃ _ => True ⦄) →
      claim C x = ok true := rfl

theorem claim.holds : claim% claim := by
  intro α C x get put
  obtain ⟨b, hb⟩ := (LawfulCheck.exists_ok_iff_spec _).mpr (get x)
  obtain ⟨u, hu⟩ := (LawfulCheck.exists_ok_iff_spec _).mpr (put x)
  simp [claim, hb, hu]

end good

/--
info: checked the claims [claim]
of CheckTest.good
-/
#guard_msgs in
#check_claims CheckTest.good

namespace bogus

/-- Returns what the parent's `get` returns, which may be `false`. -/
def claim {α : Type} (C : Child α) (x : α) : Result Bool :=
  C.parentInst.get x

/-- Proved only under the extra hypothesis that `get` returns `true`. -/
theorem claim.holds : ∀ {α : Type} (C : Child α) (x : α),
    (∀ a, C.parentInst.get a = ok true) → (∀ a, C.put a ⦃ _ => True ⦄) →
      claim C x = ok true := by
  intro α C x get _
  exact get x

end bogus

/-- error: CheckTest.bogus.claim.holds does not state `claim% CheckTest.bogus.claim` -/
#guard_msgs in
#check_claims CheckTest.bogus

/-- A trait whose `half` panics on an odd number, and what the claims assume of it. -/
structure AssumedHalves (α : Type) where
  parentInst : Parent α
  LIMIT : Result Nat
  half : α → Result α
  even : α → Result Bool
  halves : α → Result Bool

def AssumedHalves.halves.default {α : Type} (H : AssumedHalves α) (x : α) : Result Bool := do
  let even ← H.even x
  if even then do
    let _ ← H.half x
    ok true
  else ok true

namespace assumed

def claim {α : Type} (H : AssumedHalves α) (x : α) : Result Bool :=
  AssumedHalves.halves.default H x

/-- The statement grants the constant and the law, and not that `half`, `even` or `get` returns. -/
example : (claim% claim) = ∀ {α : Type} (H : AssumedHalves α) (x : α),
    H.LIMIT ⦃ _ => True ⦄ → (∀ x, AssumedHalves.halves.default H x = ok true) →
      claim H x = ok true := rfl

theorem claim.holds : claim% claim := by
  intro α H x _ law
  exact law x

end assumed

/--
info: checked the claims [claim]
of CheckTest.assumed
-/
#guard_msgs in
#check_claims CheckTest.assumed

end CheckTest
