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

theorem contract_toggle.holds : claim% contract_toggle := by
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

theorem contract_on.holds : claim% contract_on := by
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

theorem contract_guarded.holds : claim% contract_guarded := by
  intro s
  unfold contract_guarded is_on toggle
  lawful_auto

@[step] theorem contract_guarded.spec : contract_spec% contract_guarded := by
  contract_spec_of contract_guarded.holds

example : contract_spec% contract_guarded =
    ∀ s, is_on s ⦃ v => v = true ⦄ → toggle s ⦃ t => (ok (!t.on) : Result Bool) = ok true ⦄ := rfl

/-- info: checked the contracts [ContractTest.contract_guarded, ContractTest.contract_on, ContractTest.contract_toggle] -/
#guard_msgs in
#check_contracts ContractTest

end ContractTest
