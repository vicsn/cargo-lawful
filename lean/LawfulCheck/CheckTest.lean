import LawfulCheck.Check
import LawfulCheck.Result

/-! # Tests of `#check_laws`

A law whose trait implementation requires another gets the hypotheses of both, and a `holds`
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

def law {α : Type} (C : Child α) (x : α) : Result Bool := do
  let _ ← C.parentInst.get x
  C.put x
  ok true

/-- The statement grants that the parent's `get` returns, then the child's `put`. -/
example : (law% law) = ∀ {α : Type} (C : Child α) (x : α),
    (∀ a, C.parentInst.get a ⦃ _ => True ⦄) → (∀ a, C.put a ⦃ _ => True ⦄) →
      law C x = ok true := rfl

theorem law.holds : law% law := by
  intro α C x get put
  obtain ⟨b, hb⟩ := (LawfulCheck.exists_ok_iff_spec _).mpr (get x)
  obtain ⟨u, hu⟩ := (LawfulCheck.exists_ok_iff_spec _).mpr (put x)
  simp [law, hb, hu]

end good

/--
info: checked the laws [law]
of CheckTest.good
-/
#guard_msgs in
#check_laws CheckTest.good

namespace bogus

/-- Returns what the parent's `get` returns, which may be `false`. -/
def law {α : Type} (C : Child α) (x : α) : Result Bool :=
  C.parentInst.get x

/-- Proved only under the extra hypothesis that `get` returns `true`. -/
theorem law.holds : ∀ {α : Type} (C : Child α) (x : α),
    (∀ a, C.parentInst.get a = ok true) → (∀ a, C.put a ⦃ _ => True ⦄) →
      law C x = ok true := by
  intro α C x get _
  exact get x

end bogus

/-- error: CheckTest.bogus.law.holds does not state `law% CheckTest.bogus.law` -/
#guard_msgs in
#check_laws CheckTest.bogus

/-- A trait whose `half` panics on an odd number, and what the laws assume of it. -/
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

def law {α : Type} (H : AssumedHalves α) (x : α) : Result Bool :=
  AssumedHalves.halves.default H x

/-- The statement grants the constant and the trait law, and not that `half`, `even` or `get` returns. -/
example : (law% law) = ∀ {α : Type} (H : AssumedHalves α) (x : α),
    H.LIMIT ⦃ _ => True ⦄ → (∀ x, AssumedHalves.halves.default H x = ok true) →
      law H x = ok true := rfl

theorem law.holds : law% law := by
  intro α H x _ trait_law
  exact trait_law x

end assumed

/--
info: checked the laws [law]
of CheckTest.assumed
-/
#guard_msgs in
#check_laws CheckTest.assumed

/-- A `Lawful*` trait with a partial method `pop` governed by `contract_pop`:
generic callers get `is_empty` returns and the preconditioned `contract_pop` law,
and do NOT get unconditional `pop` termination. -/
structure LawfulStack (S : Type) where
  is_empty : S → Result Bool
  pop : S → Result Nat
  contract_pop : S → Result Bool

def LawfulStack.contract_pop.default {S : Type} (inst : LawfulStack S) (s : S) : Result Bool := do
  let b ← inst.is_empty s
  if b then ok true else do
    let _ ← inst.pop s
    ok true

namespace lawful_contract

def law {S : Type} (inst : LawfulStack S) (s : S) : Result Bool :=
  LawfulStack.contract_pop.default inst s

/-- `pop` has no unconditional returns hypothesis; only `is_empty` and `contract_pop` are granted. -/
example : (law% law) = ∀ {S : Type} (inst : LawfulStack S) (s : S),
    (∀ a, inst.is_empty a ⦃ _ => True ⦄) →
    (∀ a, LawfulStack.contract_pop.default inst a = ok true) →
    law inst s = ok true := rfl

theorem law.holds : law% law := by
  intro S inst s _ hpop
  exact hpop s

end lawful_contract

/--
info: checked the laws [law]
of CheckTest.lawful_contract
-/
#guard_msgs in
#check_laws CheckTest.lawful_contract

end CheckTest
