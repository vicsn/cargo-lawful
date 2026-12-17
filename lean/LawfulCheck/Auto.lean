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
5. Where the program calls a loop, `lawful_loop` applies induction over its iterations (see
   below), and the steps above run again on the body of the loop, twice for nested loops.
6. `lawful_finish` closes each goal left with `scalar_tac`, `simp_all`, `agrind`, `grind` or `aesop`.

It fails if a goal is left. Use it on each law, lemma and `have` before writing a proof by hand.
-/

@[expose] public section

namespace LawfulCheck

open Aeneas Aeneas.Std in
/-- Induction over the iterations of a loop `F`, whose state `s` has the invariant `I` and a measure `μ` that
every recursive call decreases. -/
theorem loop_induction {σ : Type u} {α : Type v} (F : σ → Result α) (μ : σ → Nat) (I : σ → Prop)
    (P : α → Prop) (step : ∀ s, I s → (∀ s', I s' → μ s' < μ s → F s' ⦃ P ⦄) → F s ⦃ P ⦄) :
    ∀ s, I s → F s ⦃ P ⦄ := by
  intro s
  induction h : μ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hs
    exact step s hs fun s' hs' hlt => ih (μ s') (h ▸ hlt) s' rfl hs'

open Lean Elab Tactic Meta

/-- Whether the definition `c` calls itself: a loop, which `lawful_loop` proves by induction. -/
meta def isRecursive (c : Name) : MetaM Bool := do
  let some eqn ← getUnfoldEqnFor? c (nonRec := true) | return false
  let ty := (← getConstInfo eqn).type
  forallTelescope ty fun _ body => return (body.appArg!.find? (·.isConstOf c)).isSome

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
    let cs ← cs.filterM fun c => return !(← isRecursive c)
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

/-- `α` if `ty` is `Result α`. -/
meta def resultOf? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``Aeneas.Std.Result 1 then return some ty.appArg! else return none

/-- The argument of the first call of a function whose name ends with `suffix` in `e`: a marker of a
loop. -/
meta def markerArg? (e : Expr) (suffix : String) : Option Expr :=
  (e.find? fun x => match x.getAppFn with
    | .const n _ => n.toString.endsWith suffix && x.getAppNumArgs == 1
    | _ => false).map (·.appArg!)

/-- The calls of `L` with `n` arguments in `e`. -/
meta partial def callsOf (L : Name) (n : Nat) (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.getAppFn.isConstOf L && e.getAppNumArgs == n then acc.push e else acc
  match e with
  | .app f a => callsOf L n a (callsOf L n f acc)
  | .lam _ d b _ | .forallE _ d b _ => callsOf L n b (callsOf L n d acc)
  | .letE _ d v b _ => callsOf L n b (callsOf L n v (callsOf L n d acc))
  | .mdata _ b | .proj _ _ b => callsOf L n b acc
  | _ => acc

/-- Applies `loop_induction` to a goal `L args ⦃ P ⦄` where `L` is a loop: a definition that calls
itself. The state is the arguments that a recursive call changes. The invariant is the argument
of a call of `lawful_invariant` in the loop's body, if any; the measure is the argument of a call of
`lawful_decreases`, if any, or the sum of the lengths of the slices of the state. Both must be
computed from the loop's arguments without calls. Leaves the step of the induction, with the
state, the invariant and the induction hypothesis introduced and the loop unfolded once, and
the invariant of the first state. -/
elab "lawful_loop" : tactic => withMainContext do
  let g ← getMainGoal
  let goal ← whnfR (← instantiateMVars (← g.getType))
  unless goal.isAppOfArity ``Aeneas.Std.WP.spec 3 do throwError "lawful_loop: not a spec"
  -- A program that starts with the loop, `do let r ← L args; k r`: the spec of the loop is that `k r`
  -- satisfies the postcondition.
  let (g, goal) ← do
    let m := goal.getArg! 1
    let bind? := if m.isAppOfArity ``Bind.bind 6 then some (m.getArg! 4, m.getArg! 5)
      else if m.isAppOfArity ``Aeneas.Std.bind 4 then some (m.getArg! 2, m.getArg! 3) else none
    match bind? with
    | some (m1, k) =>
      let α ← inferType m1
      let some β ← resultOf? α | throwError "lawful_loop: not a program"
      let Pm ← withLocalDeclD `x β fun x => do
        mkLambdaFVars #[x] (← mkAppM ``Aeneas.Std.WP.spec #[k.beta #[x], goal.getArg! 2])
      let g1 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Aeneas.Std.WP.spec #[m1, Pm])
      let rest ← withLocalDeclD `x β fun x => do
        withLocalDeclD `h (Pm.beta #[x]) fun h => mkLambdaFVars #[x, h] h
      let proof ← mkAppM ``Aeneas.Std.WP.spec_bind #[g1, rest]
      unless ← isDefEq (← inferType proof) (← g.getType) do
        throwError "lawful_loop: cannot split the program at the loop"
      g.assign proof
      pure (g1.mvarId!, ← whnfR (← instantiateMVars (← g1.mvarId!.getType)))
    | none => pure (g, goal)
  let m := goal.getArg! 1
  let P := goal.getArg! 2
  let .const L lvls := m.getAppFn | throwError "lawful_loop: not a call"
  unless ← isRecursive L do throwError "lawful_loop: {L} is not a loop"
  let args := m.getAppArgs
  let some eqn ← getUnfoldEqnFor? L (nonRec := true) | throwError "lawful_loop: no equation for {L}"
  let eqTy ← instantiateForall ((← getConstInfo eqn).type.instantiateLevelParams
    (← getConstInfo eqn).levelParams lvls) #[]
  forallTelescope eqTy fun ps eq => do
  unless ps.size == args.size do throwError "lawful_loop: {L} is not fully applied"
  let body := eq.appArg!
  -- The positions that some recursive call changes.
  let calls := callsOf L args.size body
  let changing := (List.range args.size).filter fun i =>
    calls.any fun c => c.getArg! i != ps[i]!
  if changing.isEmpty then throwError "lawful_loop: no state"
  let pure? (e : Expr) (what : String) : MetaM Expr := do
    if e.hasLooseBVars then
      throwError "lawful_loop: the {what} of {L} is computed with calls; compute it from the loop's arguments"
    return e
  let inv? ← (markerArg? body "lawful_invariant").mapM (pure? · "invariant")
  let dec? ← (markerArg? body "lawful_decreases").mapM (pure? · "measure")
  let measure ← match dec? with
    | some d => mkAppM ``Aeneas.Std.UScalar.val #[d]
    | none => do
      let lens ← changing.filterMapM fun i => do
        let ty ← whnfR (← inferType ps[i]!)
        if ty.isAppOfArity ``Aeneas.Std.Slice 1 then
          return some (← mkAppM ``Aeneas.Std.Slice.length #[ps[i]!])
        else return none
      if lens.isEmpty then throwError "lawful_loop: no measure for {L}: call lawful_decreases in its body"
      lens.tail.foldlM (fun a b => mkAppM ``HAdd.hAdd #[a, b]) lens.head!
  let invariant ← match inv? with
    | some b => mkEq b (mkConst ``Bool.true)
    | none => pure (mkConst ``True)
  -- The state: the changing arguments, as nested pairs.
  let tys ← changing.mapM fun i => inferType args[i]!
  let σ ← (tys.dropLast.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) tys.getLast!)
  let s0 ← ((changing.map (args[·]!)).dropLast.foldrM (fun a acc => mkAppM ``Prod.mk #[a, acc])
    args[changing.getLast!]!)
  let (F, μ, I) ← withLocalDeclD `s σ fun s => do
    let mut comps : Array Expr := #[]
    let mut rest := s
    for _ in [0:changing.length - 1] do
      comps := comps.push (← mkAppM ``Prod.fst #[rest])
      rest ← mkAppM ``Prod.snd #[rest]
    comps := comps.push rest
    let mut args' := args
    for (i, c) in changing.zip comps.toList do
      args' := args'.set! i c
    let ps' := ps.mapIdx fun i _ => args'[i]!
    let F ← mkLambdaFVars #[s] (mkAppN (.const L lvls) args')
    let μ ← mkLambdaFVars #[s] (measure.replaceFVars ps ps')
    let I ← mkLambdaFVars #[s] (invariant.replaceFVars ps ps')
    return (F, μ, I)
  let induction ← mkAppOptM ``LawfulCheck.loop_induction #[σ, none, F, μ, I, P]
  let step ← mkFreshExprSyntheticOpaqueMVar (← inferType induction).bindingDomain! (tag := `step)
  let thm ← mkAppOptM ``LawfulCheck.loop_induction #[σ, none, F, μ, I, P, step, s0]
  let hs ← mkFreshExprSyntheticOpaqueMVar (← inferType thm).bindingDomain! (tag := `invariant)
  let proof := mkApp thm hs
  unless ← isDefEq (← inferType proof) (← g.getType) do
    throwError "lawful_loop: the induction does not match the goal"
  g.assign proof
  replaceMainGoal [step.mvarId!, hs.mvarId!]
  -- The step: introduce the state, its invariant and the induction hypothesis, curried.
  let names := (List.range changing.length).map fun i => s!"x{i}"
  let pat := if names.length == 1 then names.head! else "⟨" ++ ", ".intercalate names ++ "⟩"
  let script := s!"(intro s hI ih; rcases s with {pat}; simp only [Prod.forall] at ih; " ++
    s!"beta_reduce at hI ih ⊢; dsimp only at hI ⊢; unfold {L.toString (escape := true)})"
  let stx ← match Parser.runParserCategory (← getEnv) `tactic script with
    | .ok stx => pure stx
    | .error e => throwError "lawful_loop: {e}"
  evalTactic stx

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

/-- Steps through the program, and splits on an `if` or a `match` where `step*` stops. -/
macro "lawful_steps" : tactic => `(tactic| ((try step*) <;> (try split) <;> (try step*) <;> (try split) <;>
  (try step*) <;> (try split) <;> (try step*)))

/-- States the goal as a spec where it can, unfolds and steps through the program. -/
macro "lawful_core" : tactic => `(tactic| ((try lawful_wp) <;> (try lawful_unfold) <;> lawful_steps <;>
  (try lawful_unfold_models) <;> lawful_steps <;> (try lawful_unfold_models) <;> lawful_steps))

/-- Closes a goal about extracted code without help, or fails. See the module documentation. -/
macro "lawful_auto" : tactic => `(tactic| (intros; lawful_core <;> (try (lawful_loop <;> lawful_core)) <;>
  (try (lawful_loop <;> lawful_core)) <;> lawful_finish))

end LawfulCheck
