import LawfulCheck.Auto
import LawfulCheck.Check

/-! # Contracts

Checked, and not trusted. A contract is a Rust function whose name starts with `contract_` and that
returns `bool`: it calls a production function first and states what that function returns, for
example

```rust
fn contract_toggle(s: Switch) -> bool {
    let t = s.toggle();
    t.on != s.on
}
```

A contract is a proof obligation, not an assumption: `#check_contracts ns` fails unless every
contract under `ns` has a theorem `holds` of the statement of a claim (`claim%`), with Lean's standard
axioms. Once proved, `contract_spec% c` states it as a step spec of its first call: if `c args`
is `do let r ← f xs; k r`, the spec is `f xs ⦃ r => k r = ok true ⦄`, under the same hypotheses.
`cargo lawful` writes it with `@[step]` after each contract, so that the proofs of the laws and of the
other contracts step over the call with it.
-/

open Lean Meta Elab Term Command

namespace LawfulCheck

open Aeneas Aeneas.Std Result in
/-- A program `do let r ← m; k r` that returns `v`: `m` returns an `r` for which `k r` returns `v`. -/
theorem spec_of_bind_eq {α β : Type _} {m : Result α} {k : α → Result β} {v : β}
    (h : (do let r ← m; k r) = ok v) : m ⦃ r => k r = ok v ⦄ := by
  cases m using Result.cases <;> simp_all

open Aeneas Aeneas.Std Result in
/-- A contract with a precondition `p` (`if !p { return true; }`) that returns `true`, where `p` holds. -/
theorem spec_of_ite_neg {p : Prop} [Decidable p] {α : Type _} {m : Result α} {k : α → Result Bool}
    (h : (if p then ok true else (do let r ← m; k r)) = ok true) (hp : ¬p) :
    m ⦃ r => k r = ok true ⦄ := by
  rw [ite_eq_right hp] at h
  exact spec_of_bind_eq h

open Aeneas Aeneas.Std Result in
/-- A contract with a precondition `q` (`if !q { return true; }`, which Aeneas writes as `if ¬q`)
that returns `true`, where `q` holds. -/
theorem spec_of_ite_not {q : Prop} [Decidable q] {α : Type _} {m : Result α} {k : α → Result Bool}
    (h : (if ¬q then ok true else (do let r ← m; k r)) = ok true) (hq : q) :
    m ⦃ r => k r = ok true ⦄ := by
  rw [ite_eq_right (not_not.mpr hq)] at h
  exact spec_of_bind_eq h

open Aeneas Aeneas.Std Result in
/-- A contract with a precondition `p` (`if p { ... } else { true }`) that returns `true`, where `p` holds. -/
theorem spec_of_ite_pos {p : Prop} [Decidable p] {α : Type _} {m : Result α} {k : α → Result Bool}
    (h : (if p then (do let r ← m; k r) else ok true) = ok true) (hp : p) :
    m ⦃ r => k r = ok true ⦄ := by
  rw [ite_eq_left hp] at h
  exact spec_of_bind_eq h

end LawfulCheck

namespace ClaimCheck

/-- Whether `n` is a contract: a definition whose last name component starts with `contract_`.
The loop of a contract, which Aeneas names `<contract>_loop`, is not one. -/
def isContract (env : Environment) (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "contract_" && !s.endsWith "_loop" && !n.isInternal &&
      (env.find? n).any (·.isDefinition)
  | _ => false

/-- The contracts under the namespace `ns`, by name. -/
def contracts (ns : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let cs := env.constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n && isContract env n then acc.push n else acc
  return cs.qsort (·.toString < ·.toString)

/-- `#check_contracts ns`: every contract under `ns` has a theorem `holds` of `claim%`. -/
elab "#check_contracts " ns:ident : command => do
  let cs ← contracts ns.getId
  for c in cs do
    let info ← getConstInfo c
    checkHolds (c ++ `holds) info.levelParams (← liftTermElabM (statement c)) m!"claim% {c}"
  logInfo m!"checked the contracts {cs.toList.map (·.toString)}"

/-- The first call and the rest of a program `do let r ← m; k r`. -/
def bindParts? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Aeneas.Std.bind 4 then some (e.getArg! 2, e.getArg! 3)
  else none

/-- Whether `e` is `ok true`. -/
def isOkTrue (e : Expr) : Bool :=
  e.isAppOfArity ``Aeneas.Std.Result.ok 2 && e.appArg!.isConstOf ``Bool.true

/-- The step spec of the first call of the contract `c`, over the universe parameters of `c`:
`∀ args, hyps → f xs ⦃ r => k r = ok true ⦄` if `c args` is `do let r ← f xs; k r`, with the precondition `p`
as one more hypothesis if it is `if p then (do ...) else ok true` or `if ¬p ...` the other way. -/
def contractSpec (c : Name) : MetaM Expr := do
  forallTelescope (← statement c) fun xs body => do
    let some (_, lhs, rhs) := body.eq? | throwError "{c} does not state an equation"
    let some e ← unfoldDefinition? lhs | throwError "cannot unfold {c}"
    let e := e.headBeta
    let (pre, e) ← if e.isAppOfArity ``ite 5 then
        let p := e.getArg! 1
        let neg := if p.isAppOfArity ``Not 1 then p.appArg! else mkNot p
        if isOkTrue (e.getArg! 3) then pure (some neg, e.getArg! 4)
        else if isOkTrue (e.getArg! 4) then pure (some p, e.getArg! 3)
        else throwError "{c} does not start with a precondition and a call"
      else pure (none, e)
    let some (m, k) := bindParts? e | throwError "{c} does not start with a call"
    let some α ← resultOf? (← inferType m) | throwError "the first call of {c} is not a program"
    let post ← withLocalDeclD `r α fun r => do
      mkLambdaFVars #[r] (← mkEq (k.beta #[r]) rhs)
    let spec ← mkAppOptM ``Aeneas.Std.WP.spec #[α, m, post]
    mkForallFVars xs (match pre with | some p => mkForall `pre .default p spec | none => spec)

/-- `contract_spec% c`: the step spec of the first call of the contract `c`. -/
elab "contract_spec% " c:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  let info ← getConstInfo c
  let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  return (← contractSpec c).instantiateLevelParams info.levelParams levels

/-- `#lawful_contracts ns`: the contracts under `ns` and whether `contract_spec%` states a spec of
each, as one line of JSON after `lawful contracts: `. It checks nothing. -/
elab "#lawful_contracts " ns:ident : command => do
  let mut entries : Array Json := #[]
  for c in ← contracts ns.getId do
    let spec ← liftTermElabM do
      try discard <| contractSpec c; pure true catch _ => pure false
    entries := entries.push <| Json.mkObj [("contract", toJson c.toString), ("spec", toJson spec)]
  logInfo m!"lawful contracts: {(Json.arr entries).compress}"

end ClaimCheck

/-- Proves `contract_spec% c` from `c.holds`. -/
macro "contract_spec_of " h:ident : tactic =>
  `(tactic| (intros; first
    | (apply LawfulCheck.spec_of_bind_eq; apply $h <;> assumption)
    | (refine LawfulCheck.spec_of_ite_not ?_ (by assumption); apply $h <;> assumption)
    | (refine LawfulCheck.spec_of_ite_neg ?_ (by assumption); apply $h <;> assumption)
    | (refine LawfulCheck.spec_of_ite_pos ?_ (by assumption); apply $h <;> assumption)))
