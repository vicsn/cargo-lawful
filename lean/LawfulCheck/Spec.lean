import Aeneas
import LawfulCheck.Check
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # Specification completeness obligations and checking

Trusted, and independent of the code under proof. This module defines the logical
obligations for specification completeness over Aeneas's `Result` monad, reusable
lemmas for discharging common obligations, and the trusted `#check_spec` command
that validates proof theorems against independently derived statements.

## Evaluation semantics

Predicates extracted from Rust return `Result Bool`. In Aeneas:
- `Result.ok true` means the predicate terminated normally and returned `true`.
- `Result.ok false` means the predicate terminated normally and returned `false`.
- `Result.fail e` means the predicate panicked, overflowed, or diverged.

A failing guard is **not** a guard returning `false`: `EvalTrue (Result.fail e)` and
`EvalFalse (Result.fail e)` are both `False`. Likewise, a Rust `Result::Err` returned
normally is `Result.ok (core.result.Result.Err e)`, distinct from `Result.fail _`.

## Trust boundary

`#check_spec thm : expected` fails unless `thm` is a theorem in the Lean environment
whose type is equal (up to universe parameter renaming) to `expected` and whose
axioms are a subset of `[propext, Classical.choice, Quot.sound]`. It rejects
weakened statements, extra hypotheses, `sorry`, custom axioms, and proofs attached
to a different target.
-/

open Lean Meta Elab Term Command
open Aeneas.Std

namespace LawfulSpec

/-- A Rust boolean predicate evaluated normally to `true`. -/
def EvalTrue (r : Result Bool) : Prop := r = Result.ok true

/-- A Rust boolean predicate evaluated normally to `false`. -/
def EvalFalse (r : Result Bool) : Prop := r = Result.ok false

/-- A Rust computation terminated normally with some value (distinct from `Result.fail`). -/
def Terminates {α : Type u} (r : Result α) : Prop := ∃ v, r = Result.ok v

/-- A clause consists of an applicability guard `G` and a postcondition `Q` on a
candidate observable outcome. -/
abbrev Clause (I : Type u) (O : Type v) := (I → Result Bool) × (I → O → Result Bool)

/-- At least one clause's guard evaluates normally to `true`. -/
def ClausesCovered {I : Type u} {O : Type v} (clauses : List (Clause I O)) (x : I) : Prop :=
  ∃ c ∈ clauses, EvalTrue (c.1 x)

/-- Every applicable clause's postcondition evaluates normally to `true` on candidate `y`. -/
def ClausesAllow {I : Type u} {O : Type v} (clauses : List (Clause I O)) (x : I) (y : O) : Prop :=
  ∀ c ∈ clauses, EvalTrue (c.1 x) → EvalTrue (c.2 x y)

/-- Nonempty domain: there exists an input where `D` evaluates normally to `true`. -/
def DomainNonEmpty {I : Type u} (D : I → Result Bool) : Prop :=
  ∃ x, EvalTrue (D x)

/-- Non-vacuous clause: there exists an input in `D` where guard `G` evaluates normally to `true`. -/
def ClauseNonVacuous {I : Type u} (D G : I → Result Bool) : Prop :=
  ∃ x, EvalTrue (D x) ∧ EvalTrue (G x)

/-- Domain coverage: every input in `D` satisfies at least one clause guard. -/
def DomainCoverage {I : Type u} {O : Type v}
    (D : I → Result Bool) (clauses : List (Clause I O)) : Prop :=
  ∀ x, EvalTrue (D x) → ClausesCovered clauses x

/-- Checked domain gap: an input in `D` that satisfies no clause guard. -/
def DomainGap {I : Type u} {O : Type v}
    (D : I → Result Bool) (clauses : List (Clause I O)) : Prop :=
  ∃ x, EvalTrue (D x) ∧ ¬ ClausesCovered clauses x

/-- Existence: every input in `D` has at least one representable allowed outcome. -/
def Existence {I : Type u} {O : Type v}
    (D : I → Result Bool) (clauses : List (Clause I O))
    (valid : O → Prop := fun _ => True) : Prop :=
  ∀ x, EvalTrue (D x) → ∃ y, valid y ∧ ClausesAllow clauses x y

/-- Checked existence hole: an input in `D` with no representable allowed outcome. -/
def ExistenceHole {I : Type u} {O : Type v}
    (D : I → Result Bool) (clauses : List (Clause I O))
    (valid : O → Prop := fun _ => True) : Prop :=
  ∃ x, EvalTrue (D x) ∧ ∀ y, valid y → ¬ ClausesAllow clauses x y

/-- Unambiguity: any two representable allowed outcomes on an input in `D` are
observably equivalent under `same`. -/
def Unambiguous {I : Type u} {O : Type v}
    (D : I → Result Bool) (clauses : List (Clause I O))
    (same : O → O → Prop) (valid : O → Prop := fun _ => True) : Prop :=
  ∀ x a b, EvalTrue (D x) → valid a → valid b →
    ClausesAllow clauses x a → ClausesAllow clauses x b → same a b

/-- Checked ambiguity witness: one input in `D` and two representable allowed outcomes
whose observations differ under `same`. -/
def Ambiguous {I : Type u} {O : Type v}
    (D : I → Result Bool) (clauses : List (Clause I O))
    (same : O → O → Prop) (valid : O → Prop := fun _ => True) : Prop :=
  ∃ x a b, EvalTrue (D x) ∧ valid a ∧ valid b ∧
    ClausesAllow clauses x a ∧ ClausesAllow clauses x b ∧ ¬ same a b

/-- Production conformance: on every input in `D`, the actual extracted operation `run`
terminates normally with a representable outcome permitted by all applicable clauses. -/
def Conformance {I : Type u} {O : Type v}
    (D : I → Result Bool) (run : I → Result O)
    (clauses : List (Clause I O)) (valid : O → Prop := fun _ => True) : Prop :=
  ∀ x, EvalTrue (D x) → ∃ y, run x = Result.ok y ∧ valid y ∧ ClausesAllow clauses x y

/-- Trigger reachability: there exists an input in `D` where `run` terminates normally
and the trigger predicate (e.g. acceptance) evaluates normally to `true`. -/
def TriggerReachable {I : Type u} {O : Type v}
    (D : I → Result Bool) (run : I → Result O) (trigger : I → O → Result Bool) : Prop :=
  ∃ x y, EvalTrue (D x) ∧ run x = Result.ok y ∧ EvalTrue (trigger x y)

/-- Trigger unreachability: no input in `D` causes `run` to satisfy `trigger`. -/
def TriggerUnreachable {I : Type u} {O : Type v}
    (D : I → Result Bool) (run : I → Result O) (trigger : I → O → Result Bool) : Prop :=
  ∀ x y, EvalTrue (D x) → run x = Result.ok y → ¬ EvalTrue (trigger x y)

/-- Equivalence laws for a custom observable equivalence relation `same`. -/
def EquivLaws {O : Type v} (same : O → O → Prop) : Prop :=
  (∀ a, same a a) ∧
  (∀ a b, same a b → same b a) ∧
  (∀ a b c, same a b → same b c → same a c)

/-- Observable equivalence lifted from a Rust boolean comparator `eqFn`. -/
def RustSame {O : Type v} (eqFn : O → O → Result Bool) (a b : O) : Prop :=
  EvalTrue (eqFn a b)

/-- Within-environment unambiguity: for every admissible environment `e`, the contract
uniquely determines the observation. Note that this still allows different environments
`e₁, e₂` to yield different outcomes. -/
def EnvUnambiguous {E : Type w} {I : Type u} {O : Type v}
    (admissible : E → Prop)
    (D : E → I → Result Bool)
    (clauses : E → List (Clause I O))
    (same : O → O → Prop)
    (valid : O → Prop := fun _ => True) : Prop :=
  ∀ e, admissible e → Unambiguous (D e) (clauses e) same valid

/-- Across-environment external independence: any two admissible environments agree on
the observation for every shared in-domain input. -/
def EnvIndependent {E : Type w} {I : Type u} {O : Type v}
    (admissible : E → Prop)
    (D : E → I → Result Bool)
    (clauses : E → List (Clause I O))
    (same : O → O → Prop)
    (valid : O → Prop := fun _ => True) : Prop :=
  ∀ e₁ e₂, admissible e₁ → admissible e₂ →
    ∀ x a b, EvalTrue (D e₁ x) → EvalTrue (D e₂ x) →
      valid a → valid b →
      ClausesAllow (clauses e₁) x a → ClausesAllow (clauses e₂) x b → same a b

/-- Checked across-environment variation witness: two admissible environments permit
different observations on the same in-domain input. -/
def EnvDependent {E : Type w} {I : Type u} {O : Type v}
    (admissible : E → Prop)
    (D : E → I → Result Bool)
    (clauses : E → List (Clause I O))
    (same : O → O → Prop)
    (valid : O → Prop := fun _ => True) : Prop :=
  ∃ e₁ e₂ x a b, admissible e₁ ∧ admissible e₂ ∧
    EvalTrue (D e₁ x) ∧ EvalTrue (D e₂ x) ∧
    valid a ∧ valid b ∧
    ClausesAllow (clauses e₁) x a ∧ ClausesAllow (clauses e₂) x b ∧ ¬ same a b

/-! ## Reusable discharge lemmas -/

open Aeneas Aeneas.Std in
/-- Any verified `Conformance` proof yields an Aeneas WP step spec for modular call-site
reasoning (`@[step] theorem my_run.spec := conformance.step`). -/
theorem Conformance.step {I : Type u} {O : Type v}
    {D : I → Result Bool} {run : I → Result O}
    {clauses : List (Clause I O)} {valid : O → Prop}
    (h : Conformance D run clauses valid) (x : I) (hx : EvalTrue (D x)) :
    run x ⦃ y => valid y ∧ ClausesAllow clauses x y ⦄ := by
  obtain ⟨y, hrun, hv, ha⟩ := h x hx
  simp [hrun, hv, ha]

/-- Behavioral refinement (subtyping): `(D_sub, clauses_sub)` refines `(D_super, clauses_super)`
when its domain is at least as wide (contravariant preconditions) and its allowed outcomes are
at least as strong on `D_super` (covariant postconditions). -/
def Refines {I : Type u} {O : Type v}
    (D_super : I → Result Bool) (clauses_super : List (Clause I O))
    (D_sub : I → Result Bool) (clauses_sub : List (Clause I O)) : Prop :=
  (∀ x, EvalTrue (D_super x) → EvalTrue (D_sub x)) ∧
  (∀ x y, EvalTrue (D_super x) → ClausesAllow clauses_sub x y → ClausesAllow clauses_super x y)

/-- Refinement is reflexive. -/
theorem Refines.refl {I : Type u} {O : Type v}
    (D : I → Result Bool) (clauses : List (Clause I O)) :
    Refines D clauses D clauses :=
  ⟨fun _ h => h, fun _ _ _ h => h⟩

/-- Refinement is transitive. -/
theorem Refines.trans {I : Type u} {O : Type v}
    {D₁ D₂ D₃ : I → Result Bool} {c₁ c₂ c₃ : List (Clause I O)}
    (h₁₂ : Refines D₁ c₁ D₂ c₂) (h₂₃ : Refines D₂ c₂ D₃ c₃) :
    Refines D₁ c₁ D₃ c₃ :=
  ⟨fun x hx => h₂₃.1 x (h₁₂.1 x hx),
   fun x y hx hy => h₁₂.2 x y hx (h₂₃.2 x y (h₁₂.1 x hx) hy)⟩

/-- Soundness of behavioral refinement: if a sub-spec refines a super-spec and `run` conforms
to the sub-spec, then `run` automatically conforms to the super-spec. -/
theorem Refines.conformance {I : Type u} {O : Type v}
    {D_super D_sub : I → Result Bool}
    {clauses_super clauses_sub : List (Clause I O)}
    {run : I → Result O} {valid : O → Prop}
    (href : Refines D_super clauses_super D_sub clauses_sub)
    (hsub : Conformance D_sub run clauses_sub valid) :
    Conformance D_super run clauses_super valid := by
  intro x hx
  obtain ⟨y, hrun, hv, ha⟩ := hsub x (href.1 x hx)
  exact ⟨y, hrun, hv, href.2 x y hx ha⟩

/-- A verified terminating production execution and conformance supplies an existence witness. -/
theorem existence_of_conformance {I : Type u} {O : Type v}
    {D : I → Result Bool} {run : I → Result O}
    {clauses : List (Clause I O)} {valid : O → Prop}
    (h : Conformance D run clauses valid) : Existence D clauses valid := by
  intro x hx
  obtain ⟨y, _, hv, ha⟩ := h x hx
  exact ⟨y, hv, ha⟩

/-- A single clause whose guard is the domain trivially covers the domain. -/
theorem domainCoverage_single {I : Type u} {O : Type v}
    (D : I → Result Bool) (Q : I → O → Result Bool) :
    DomainCoverage D [(D, Q)] := by
  intro x hx
  exact ⟨(D, Q), by simp, hx⟩

/-- When `ClausesAllow` characterizes a total function `f` on `D`, the contract is unambiguous
with respect to equality. -/
theorem unambiguous_of_eq_fn {I : Type u} {O : Type v}
    {D : I → Result Bool} {clauses : List (Clause I O)} {valid : O → Prop}
    (f : I → O)
    (h : ∀ x y, EvalTrue (D x) → valid y → ClausesAllow clauses x y → y = f x) :
    Unambiguous D clauses Eq valid := by
  intro x a b hx hva hvb ha hb
  rw [h x a hx hva ha, h x b hx hvb hb]

/-- Equality satisfies `EquivLaws`. -/
theorem equivLaws_eq {O : Type v} : EquivLaws (O := O) Eq :=
  ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2⟩

/-- `DomainGap` refutes `DomainCoverage`. -/
theorem not_domainCoverage_of_gap {I : Type u} {O : Type v}
    {D : I → Result Bool} {clauses : List (Clause I O)}
    (h : DomainGap D clauses) : ¬ DomainCoverage D clauses := by
  intro hcov
  obtain ⟨x, hx, hng⟩ := h
  exact hng (hcov x hx)

/-- `ExistenceHole` refutes `Existence`. -/
theorem not_existence_of_hole {I : Type u} {O : Type v}
    {D : I → Result Bool} {clauses : List (Clause I O)} {valid : O → Prop}
    (h : ExistenceHole D clauses valid) : ¬ Existence D clauses valid := by
  intro hex
  obtain ⟨x, hx, hno⟩ := h
  obtain ⟨y, hv, ha⟩ := hex x hx
  exact hno y hv ha

/-- `Ambiguous` refutes `Unambiguous`. -/
theorem not_unambiguous_of_ambiguous {I : Type u} {O : Type v}
    {D : I → Result Bool} {clauses : List (Clause I O)}
    {same : O → O → Prop} {valid : O → Prop}
    (h : Ambiguous D clauses same valid) : ¬ Unambiguous D clauses same valid := by
  intro hun
  obtain ⟨x, a, b, hx, hva, hvb, ha, hb, hneq⟩ := h
  exact hneq (hun x a b hx hva hvb ha hb)

/-- `EnvDependent` refutes `EnvIndependent`. -/
theorem not_envIndependent_of_dependent {E : Type w} {I : Type u} {O : Type v}
    {admissible : E → Prop} {D : E → I → Result Bool}
    {clauses : E → List (Clause I O)} {same : O → O → Prop} {valid : O → Prop}
    (h : EnvDependent admissible D clauses same valid) :
    ¬ EnvIndependent admissible D clauses same valid := by
  intro hind
  obtain ⟨e₁, e₂, x, a, b, he₁, he₂, hd₁, hd₂, hva, hvb, ha, hb, hneq⟩ := h
  exact hneq (hind e₁ e₂ he₁ he₂ x a b hd₁ hd₂ hva hvb ha hb)

/-! ## Trusted specification checker commands -/

/-- Check that `thm` exists as a theorem, has type definitionally equal (with universe
renaming) to `expected`, and depends only on Lean's three standard axioms. -/
def checkSpecTheorem (thm : Name) (expected : Expr) (label : String) : CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo proof) := env.find? thm
    | throwError "spec check failed ({label}): no theorem {thm}"
  let expectedMVars := expected
  let ok ← liftTermElabM do
    let levels ← proof.levelParams.mapM fun _ => mkFreshLevelMVar
    let proofTy := proof.type.instantiateLevelParams proof.levelParams levels
    isDefEq proofTy expectedMVars
  unless ok do
    throwError "spec check failed ({label}): theorem {thm} does not match derived obligation"
  for ax in ← collectAxioms thm do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "spec check failed ({label}): theorem {thm} depends on forbidden axiom {ax}"
  let json := Json.mkObj [
    ("label", toJson label),
    ("theorem", toJson thm.toString),
    ("status", toJson "proved")
  ]
  logInfo m!"spec check: {json.compress}"

/-- `#check_spec "label" thm : expected_type`: validate that `thm` proves `expected_type`
with no extra hypotheses, no `sorry`, and no forbidden axioms. -/
elab "#check_spec " label:str thm:ident " : " ty:term : command => do
  let thmName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo thm)
  let expected ← liftTermElabM do
    let e ← elabType ty
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  checkSpecTheorem thmName expected label.getString

/-- Collect all constants transitively referenced by definition `fn` under `root`. -/
partial def transitiveDeps (env : Environment) (root fn : Name) : Array Name := Id.run do
  let mut seen : NameSet := NameSet.empty.insert fn
  let mut stack := #[fn]
  let mut out := #[]
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    let used : Array Name := match env.find? c with
      | some (.defnInfo d) => d.value.getUsedConstants
      | some (.opaqueInfo d) => d.value.getUsedConstants
      | some (.thmInfo d) => d.value.getUsedConstants
      | _ => #[]
    for d in used do
      if root.isPrefixOf d && !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
        out := out.push d
  return out.qsort (·.toString < ·.toString)

/-- `#spec_deps "label" fn`: emit JSON listing every constant in the same crate namespace
that `fn` transitively references, plus every axiom if `fn` is a theorem. Used to detect
circular specifications (e.g., `allows` calling the production target) and per-proof
assumptions. -/
elab "#spec_deps " label:str fn:ident : command => do
  let fnName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let env ← getEnv
  let root := fnName.getRoot
  let deps := transitiveDeps env root fnName
  let axioms ← collectAxioms fnName
  let json := Json.mkObj [
    ("label", toJson label.getString),
    ("constant", toJson fnName.toString),
    ("deps", toJson (deps.map (·.toString))),
    ("axioms", toJson (axioms.map (·.toString)))
  ]
  logInfo m!"spec deps: {json.compress}"

/-- `#probe_spec "label" thm : expected_type`: automatically attempt a derived obligation.
If `thm` is absent from the environment, emits `status: "missing"` without failing.
If `thm` is present, validates its type and axioms identically to `#check_spec` (failing
on mismatch or forbidden axioms) and emits its `spec deps:` trace. -/
elab "#probe_spec " label:str thm:ident " : " ty:term : command => do
  let env ← getEnv
  let raw := thm.getId
  let resolved? : Option Name ←
    if (env.find? raw).isSome then
      pure (some raw)
    else
      try
        let n ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo thm)
        pure (some n)
      catch _ =>
        pure none
  match resolved? with
  | none =>
    let json := Json.mkObj [
      ("label", toJson label.getString),
      ("theorem", toJson raw.toString),
      ("status", toJson "missing")
    ]
    logInfo m!"spec check: {json.compress}"
  | some thmName =>
    let expected ← liftTermElabM do
      let e ← elabType ty
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    checkSpecTheorem thmName expected label.getString
    let root := thmName.getRoot
    let deps := transitiveDeps env root thmName
    let axioms ← collectAxioms thmName
    let djson := Json.mkObj [
      ("label", toJson (label.getString ++ "::proof")),
      ("constant", toJson thmName.toString),
      ("deps", toJson (deps.map (·.toString))),
      ("axioms", toJson (axioms.map (·.toString)))
    ]
    logInfo m!"spec deps: {djson.compress}"

end LawfulSpec
