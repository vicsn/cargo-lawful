module

public import Aeneas
public import LawfulCheck.Result
public meta import Lean

/-! # Automation for the proofs of the laws

Checked, and not trusted: a proof that uses these tactics is checked by Lean like any other.

`lawful_auto` tries to close a goal about extracted code without help:

0. It introduces the universally quantified variables and the hypotheses.
1. `lawful_wp` states a goal `∃ v, f = ok v`, `∃ v, f = ok v ∧ P v` or `f = ok v` as a spec, which
   `step*` can use.
2. `lawful_unfold` unfolds the extracted definitions (of a module `<Lib>.Gen.Funs`) that occur in
   the goal.
3. `step*` steps through the program with the `@[step]` specs and the hypotheses in spec form.
4. Where `step*` stops, `lawful_unfold_models` unfolds the models of Rust functions of the Aeneas
   library (`@[rust_fun]`) in the goal, and `step*` runs again, twice.
5. `lawful_finish` closes each goal left with `scalar_tac`, `simp_all`, `agrind`, `grind` or `aesop`.

It fails if a goal is left. Use it on each law, lemma and `have` before writing a proof by hand.
-/

@[expose] public section

namespace LawfulCheck

open Lean Elab Tactic Meta

/-- Unfolds the definitions that occur in the goal and satisfy `pick`, then those that this
reveals, four rounds at most, each definition once. It leaves the matchers of `match`
expressions, on which `step*` splits. Fails if it unfolds nothing. -/
meta def unfoldWhere (what : String) (pick : Environment → Name → Bool) : TacticM Unit :=
  withMainContext do
  let env ← getEnv
  let insts := (Lean.Meta.instanceExtension.getState env).instanceNames
  let mut progress := false
  let mut seen : Array Name := #[]
  for _ in [0:4] do
    if (← getUnsolvedGoals).isEmpty then break
    let t ← instantiateMVars (← getMainTarget)
    let cs := t.getUsedConstants.filter fun c =>
      pick env c && ((env.find? c).map (·.isDefinition)).getD false && !seen.contains c &&
        !insts.contains c && !isMatcherCore env c && !c.isInternalDetail
    if cs.isEmpty then break
    seen := seen ++ cs
    for c in cs do
      try
        evalTactic (← `(tactic| unfold $(mkIdent c):ident))
        progress := true
      catch _ => pure ()
  unless progress do throwError "{what}: nothing to unfold"

/-- Whether `c` is defined in a module `<Lib>.Gen.Funs`, the extracted functions. -/
meta def isExtracted (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => (env.header.moduleNames[i.toNat]!).toString.endsWith ".Gen.Funs"
  | none => false

/-- The Lean definitions that model Rust functions: those with the attribute `rust_fun`. -/
meta def models (env : Environment) : Std.HashSet Name :=
  (Aeneas.Extract.rustFuns.ext.getState env).foldl (init := {}) fun s (_, _, info) =>
    match info.extract with
    | some e => (s.insert e.toName).insert ("Aeneas.Std." ++ e).toName
    | none => s

/-- Unfolds the extracted definitions that occur in the goal. -/
elab "lawful_unfold" : tactic => unfoldWhere "lawful_unfold" isExtracted

/-- Unfolds the extracted definitions and the models of Rust functions that occur in the goal. -/
elab "lawful_unfold_models" : tactic => do
  let ms := models (← getEnv)
  unfoldWhere "lawful_unfold_models" fun env c => isExtracted env c || ms.contains c

/-- States a goal `∃ v, f = ok v`, `∃ v, f = ok v ∧ P v` or `f = ok v` as a spec of `f`. -/
macro "lawful_wp" : tactic =>
  `(tactic| first
    | (apply (LawfulCheck.exists_ok_iff_spec _).mpr)
    | (apply LawfulCheck.exists_of_spec)
    | (apply LawfulCheck.ok_of_spec))

/-- Closes a goal with one of `scalar_tac`, `simp_all`, `agrind`, `grind` and `aesop`, which may
call `scalar_tac` on the goals it splits into. -/
macro "lawful_finish" : tactic => `(tactic| first
  | done
  | scalar_tac
  | (simp_all; done)
  | agrind
  | grind
  | (aesop (add unsafe 80% (by scalar_tac)) (config := { terminal := true })))

/-- Closes a goal about extracted code without help, or fails. See the module documentation. -/
macro "lawful_auto" : tactic => `(tactic| (intros; (try lawful_wp) <;> (try lawful_unfold) <;> (try step*) <;>
  (try lawful_unfold_models) <;> (try step*) <;> (try lawful_unfold_models) <;> (try step*) <;>
  lawful_finish))

end LawfulCheck
