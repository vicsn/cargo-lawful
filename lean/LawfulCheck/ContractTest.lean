import LawfulCheck.Contract

/-! # Tests of contracts -/

open Aeneas Aeneas.Std Result

namespace ContractTest

structure Switch where
  on : Bool

def toggle (s : Switch) : Result Switch := ok { on := !s.on }

/-- The extraction of `fn contract_toggle(s: Switch) -> bool { let t = toggle(s); t.on != s.on }`. -/
def contract_toggle (s : Switch) : Result Bool := do
  let t ← toggle s
  ok (t.on != s.on)

theorem contract_toggle.holds : law% contract_toggle := by
  intro s
  unfold contract_toggle toggle
  lawful_auto

@[step] theorem contract_toggle.spec : contract_spec% contract_toggle := by
  contract_spec_of contract_toggle.holds

example : contract_spec% contract_toggle =
    ∀ s, toggle s ⦃ t => (ok (t.on != s.on) : Result Bool) = ok true ⦄ := rfl

/-- A caller steps over `toggle` with the spec. -/
example (s : Switch) : (do let t ← toggle s; ok (t.on == s.on) : Result Bool) = ok false := by
  apply LawfulCheck.ok_of_spec
  step*

/-- A contract with a precondition: the extraction of
`fn contract_on(s: Switch) -> bool { if !s.on { return true; } let t = toggle(s); !t.on }`. -/
def contract_on (s : Switch) : Result Bool :=
  if ¬ (s.on = true) then ok true else do
    let t ← toggle s
    ok (!t.on)

theorem contract_on.holds : law% contract_on := by
  intro s
  unfold contract_on toggle
  lawful_auto

@[step] theorem contract_on.spec : contract_spec% contract_on := by
  contract_spec_of contract_on.holds

example : contract_spec% contract_on =
    ∀ s, s.on = true → toggle s ⦃ t => (ok (!t.on) : Result Bool) = ok true ⦄ := rfl

/-- Whether a switch is on, as a call. -/
def is_on (s : Switch) : Result Bool := ok s.on

/-- A precondition computed by a call: the extraction of
`fn contract_guarded(s: Switch) -> bool { if !is_on(s) { return true; } let t = toggle(s); !t.on }`. -/
def contract_guarded (s : Switch) : Result Bool := do
  let v ← is_on s
  if ¬ (v = true) then ok true else do
    let t ← toggle s
    ok (!t.on)

theorem contract_guarded.holds : law% contract_guarded := by
  intro s
  unfold contract_guarded is_on toggle
  lawful_auto

@[step] theorem contract_guarded.spec : contract_spec% contract_guarded := by
  contract_spec_of contract_guarded.holds

example : contract_spec% contract_guarded =
    ∀ s, is_on s ⦃ v => v = true ⦄ → toggle s ⦃ t => (ok (!t.on) : Result Bool) = ok true ⦄ := rfl

/-- Chained pure preconditions: `if !s.on { return true; } if !extra { return true; } ...` -/
def contract_chained_pure (s : Switch) (extra : Bool) : Result Bool :=
  if ¬ (s.on = true) then ok true else
    if ¬ (extra = true) then ok true else do
      let t ← toggle s
      ok (!t.on)

theorem contract_chained_pure.holds : law% contract_chained_pure := by
  intro s extra
  unfold contract_chained_pure toggle
  lawful_auto

@[step] theorem contract_chained_pure.spec : contract_spec% contract_chained_pure := by
  contract_spec_of contract_chained_pure.holds

example : contract_spec% contract_chained_pure =
    ∀ s extra, s.on = true → extra = true →
      toggle s ⦃ t => (ok (!t.on) : Result Bool) = ok true ⦄ := rfl

/-- Clone snapshot before target call (`old` state pattern). -/
def Switch.clone (s : Switch) : Result Switch := ok s

def contract_clone_snapshot (s : Switch) : Result Bool := do
  let before ← Switch.clone s
  let t ← toggle s
  ok (t.on != before.on)

theorem contract_clone_snapshot.holds : law% contract_clone_snapshot := by
  intro s
  unfold contract_clone_snapshot Switch.clone toggle
  lawful_auto

@[step] theorem contract_clone_snapshot.spec : contract_spec% contract_clone_snapshot := by
  contract_spec_of contract_clone_snapshot.holds

example : contract_spec% contract_clone_snapshot =
    ∀ s before, Switch.clone s = ok before →
      toggle s ⦃ t => (ok (t.on != before.on) : Result Bool) = ok true ⦄ := rfl

/-- Setup call before a target-name-matched call (`contract_toggle_after_setup` -> matches `toggle`). -/
def make_switch (on : Bool) : Result Switch := ok { on := on }

def contract_setup_toggle (on : Bool) : Result Bool := do
  let s ← make_switch on
  let t ← toggle s
  ok (t.on != s.on)

theorem contract_setup_toggle.holds : law% contract_setup_toggle := by
  intro on
  unfold contract_setup_toggle make_switch toggle
  lawful_auto

theorem contract_setup_toggle.spec : contract_spec% contract_setup_toggle := by
  contract_spec_of contract_setup_toggle.holds

example : contract_spec% contract_setup_toggle =
    ∀ on s, make_switch on = ok s →
      toggle s ⦃ t => (ok (t.on != s.on) : Result Bool) = ok true ⦄ := rfl

/-- Trait method contract via `impl_contract_spec%`. -/
structure LawfulSwitch (Self : Type) where
  flip : Self → Result Self
  is_on : Self → Result Bool
  contract_flip : Self → Result Bool

def LawfulSwitch.contract_flip.default {Self : Type} (self : LawfulSwitch Self) (s : Self) :
    Result Bool := do
  let t ← self.flip s
  let b1 ← self.is_on s
  let b2 ← self.is_on t
  ok (b2 != b1)

def switchInst : LawfulSwitch Switch where
  flip := toggle
  is_on := is_on
  contract_flip := LawfulSwitch.contract_flip.default
    { flip := toggle, is_on := is_on, contract_flip := fun _ => ok true }

theorem switchInst.contract_flip.holds : lawful% switchInst contract_flip := by
  intro s
  unfold LawfulSwitch.contract_flip.default switchInst toggle is_on
  lawful_auto

theorem switchInst.contract_flip.spec : impl_contract_spec% switchInst contract_flip := by
  contract_spec_of switchInst.contract_flip.holds

/-- Generic caller over a `Lawful*` trait with a preconditioned `contract_pop`:
`contract_spec_of` turns the local trait-contract hypothesis into a WP step spec. -/
structure LawfulStack (S : Type) where
  is_empty : S → Result Bool
  pop : S → Result Nat
  contract_pop : S → Result Bool

def LawfulStack.contract_pop.default {S : Type} (inst : LawfulStack S) (s : S) : Result Bool := do
  let b ← inst.is_empty s
  if b then ok true else do
    let _ ← inst.pop s
    ok true

example {S : Type} (inst : LawfulStack S)
    (hpop : ∀ s, LawfulStack.contract_pop.default inst s = ok true) :
    ∀ s, inst.is_empty s ⦃ b => b ≠ true ⦄ → inst.pop s ⦃ _ => (ok true : Result Bool) = ok true ⦄ := by
  contract_spec_of hpop

/--
info: checked the contracts [ContractTest.contract_chained_pure,
 ContractTest.contract_clone_snapshot,
 ContractTest.contract_guarded,
 ContractTest.contract_on,
 ContractTest.contract_setup_toggle,
 ContractTest.contract_toggle]
-/
#guard_msgs in
#check_contracts ContractTest

end ContractTest
