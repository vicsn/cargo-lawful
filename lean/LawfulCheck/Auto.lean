module

public import Aeneas
public import LawfulCheck.Result
public meta import Lean

/-! # Automation for the proofs of the trait laws

Checked, and not trusted: a proof that uses these tactics is checked by Lean like any other.

`lawful_auto` tries to close a goal about extracted code without help:

0. It introduces the universally quantified variables and the hypotheses.
1. `lawful_wp` states a goal `∃ v, f = ok v`, `∃ v, f = ok v ∧ P v` or `f = ok v` as a spec, which
   `step*` can use, and `lawful_unfold_top` unfolds the function the goal is about.
2. `lawful_run` executes the program symbolically: `step*` steps with the `@[step]` specs and the hypotheses
   in spec form; where it stops, the first call of the program decides the next move: split an
   `if` or a `match`, prove a loop by induction over its iterations (`lawful_loop`), or unfold an
   extracted function or a model of a Rust function (with the attribute `rust_fun`), on demand.
3. `lawful_finish` closes each goal left with `scalar_tac`, `simp_all`, `agrind`, `grind` or `aesop`.

It fails if a goal is left. Use it on each trait law, lemma and `have` before writing a proof by hand.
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

open Aeneas Aeneas.Std in
/-- Splits a program on an `if`. -/
theorem spec_ite {α : Type _} {c : Prop} [Decidable c] {a b : Result α} {P : α → Prop}
    (ht : c → a ⦃ P ⦄) (he : ¬c → b ⦃ P ⦄) : (if c then a else b) ⦃ P ⦄ := by
  split <;> simp_all

open Aeneas Aeneas.Std in
/-- Splits a program that starts with an `if`. -/
theorem spec_bind_ite {α β : Type _} {c : Prop} [Decidable c] {a b : Result α} {k : α → Result β}
    {P : β → Prop} (ht : c → (do let x ← a; k x) ⦃ P ⦄) (he : ¬c → (do let x ← b; k x) ⦃ P ⦄) :
    (do let x ← (if c then a else b); k x) ⦃ P ⦄ := by
  split <;> simp_all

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

/-- Unfolds the extracted function a goal `f xs = ...` or `f xs ⦃ P ⦄` is about, and nothing else. -/
elab "lawful_unfold_top" : tactic => withMainContext do
  let env ← getEnv
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let m := if t.isAppOfArity ``Aeneas.Std.WP.spec 3 then t.getArg! 1
    else if let some (_, lhs, _) := t.eq? then lhs else t
  let .const c _ := m.getAppFn | throwError "lawful_unfold_top: no function"
  unless isExtracted env c && !(← isRecursive c) do throwError "lawful_unfold_top: {c}"
  evalTactic (← `(tactic| unfold $(mkIdent c):ident))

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

/-- The Boolean atoms of `e`: its subterms of type `Bool` that are variables or applications other than the
Boolean connectives and comparisons. -/
meta def boolAtoms (e : Expr) : MetaM (Array Expr) := do
  let connectives := [``and, ``or, ``not, ``bne, ``BEq.beq, ``Decidable.decide, ``xor,
    ``Bool.true, ``Bool.false, ``Bool.and, ``Bool.or, ``Bool.not, ``Bool.xor, ``ite, ``dite]
  let rec visit (x : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    if x.hasLooseBVars then return acc
    let acc ← match x with
      | .app f a => do visit a (← visit f acc)
      | .mdata _ b => visit b acc
      | _ => pure acc
    if x.isFVar || x.isApp then
      if let .const c _ := x.getAppFn then
        if connectives.contains c then return acc
      if (← try isDefEq (← inferType x) (mkConst ``Bool) catch _ => pure false) && !acc.contains x then
        return acc.push x
    return acc
  visit e #[]

/-- Splits on the Boolean atoms of the goal and of the hypotheses, at most four, and closes each case
with `simp_all`. -/
elab "lawful_bool_cases" : tactic => withMainContext do
  let mut atoms : Array Expr := #[]
  for e in (← getLCtx).getFVars.toList ++ [← getMainTarget] do
    let ty ← if e == (← getMainTarget) then pure e else inferType e
    if (← inferType ty).isProp then
      for a in ← boolAtoms (← instantiateMVars ty) do
        unless atoms.contains a do atoms := atoms.push a
  if atoms.isEmpty || atoms.size > 4 then throwError "lawful_bool_cases: {atoms.size} atoms"
  for a in atoms do
    let stx ← Lean.PrettyPrinter.delab a
    evalTactic (← `(tactic| all_goals cases _ : $stx))
  evalTactic (← `(tactic| all_goals simp_all))
  unless (← getGoals).isEmpty do throwError "lawful_bool_cases: goals left"

/-- Fails with the goal that `lawful_auto` could not close, where its steps stopped. -/
elab "lawful_stuck" : tactic => withMainContext do
  throwError "lawful_auto steps through the program and stops at this goal, which none of scalar_tac, simp_all, agrind, grind, aesop and a split on its Booleans closes. Prove it by hand from here: unfold the functions that the law calls, cases on its input, step*, then the facts that the goal lacks.\n{← getMainGoal}"

/-- Closes a goal with one of `scalar_tac, `simp_all`, `agrind`, `grind` and `aesop`, which may
call `scalar_tac` on the goals it splits into. -/
macro "lawful_finish" : tactic => `(tactic| first
  | done
  | scalar_tac
  | (simp only [global_simps] at *; scalar_tac)
  | (simp_all; done)
  | agrind
  | grind
  | (aesop (add unsafe 80% (by scalar_tac)) (config := { terminal := true }))
  | lawful_bool_cases
  | lawful_stuck)

/-- The first call of a program: the program, or the first call of the first part of a `bind`. -/
meta partial def firstCall (e : Expr) : Expr :=
  if e.isAppOfArity ``Bind.bind 6 then firstCall (e.getArg! 4)
  else if e.isAppOfArity ``Aeneas.Std.bind 4 then firstCall (e.getArg! 2)
  else e

/-- One move on a goal `m ⦃ P ⦄` where `step*` stopped, chosen by the first call of `m`: split an
`if` or a `match`, start an induction over a loop, or unfold an extracted function or a model of a
Rust function. Whether it moved. -/
meta def lawfulMove : TacticM Bool := withMainContext do
  let env ← getEnv
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  unless t.isAppOfArity ``Aeneas.Std.WP.spec 3 do return false
  let call := firstCall (t.getArg! 1)
  let .const c _ := call.getAppFn | return false
  let attempt (tac : TacticM Unit) : TacticM Bool := do
    let s ← saveState
    try tac; return true catch _ => s.restore; return false
  if c == ``ite then
    return ← attempt (evalTactic (← `(tactic| first
      | refine LawfulCheck.spec_bind_ite (fun _ => ?_) (fun _ => ?_)
      | refine LawfulCheck.spec_ite (fun _ => ?_) (fun _ => ?_))))
  if let some info ← getMatcherInfo? c then
    -- A match on a variable: case on it, then reduce the match.
    if let some d := call.getArg? (info.numParams + 1) then
      if d.isFVar then
        if ← attempt (do
            let gs ← (← getMainGoal).cases d.fvarId!
            setGoals (gs.map (·.mvarId)).toList
            evalTactic (← `(tactic| all_goals dsimp only))) then
          return true
    return ← attempt (evalTactic (← `(tactic| split)))
  if c == ``dite then
    return ← attempt (evalTactic (← `(tactic| split)))
  -- A pattern `let (a, b) := p`, which Aeneas writes `uncurry (fun a b => ...) p`: case on `p`.
  if c == ``Aeneas.Std.uncurry && call.getAppNumArgs == 5 then
    return ← attempt (do
      let p := call.getArg! 4
      if p.isFVar then
        let gs ← (← getMainGoal).cases p.fvarId!
        setGoals (gs.map (·.mvarId)).toList
      evalTactic (← `(tactic| all_goals rw [Aeneas.Std.uncurry_apply_pair])))
  if ← isRecursive c then
    return ← attempt (evalTactic (← `(tactic| lawful_loop)))
  if isExtracted env c || (models env).contains c then
    return ← attempt (evalTactic (← `(tactic| unfold $(mkIdent c):ident)))
  -- A method of an extracted trait implementation: unfold the implementation.
  if let some info ← getProjectionFnInfo? c then
    if let some major := call.getArg? info.numParams then
      if let .const d _ := major.getAppFn then
        if isExtracted env d then
          return ← attempt (evalTactic (← `(tactic| simp only [$(mkIdent d):ident])))
  return false

/-- Symbolic execution: on each goal, `step*` as far as the specs go, then one move (see
`lawfulMove`), again and again while something moves, at most `fuel` times. -/
meta partial def lawfulRun (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then return
  let mut next : Array MVarId := #[]
  let mut moved := false
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    try evalTactic (← `(tactic| step*)) catch _ => pure ()
    for g' in ← getGoals do
      setGoals [g']
      if ← lawfulMove then moved := true
      next := next ++ (← getGoals).toArray
  setGoals next.toList
  if moved then lawfulRun (fuel - 1)

/-- Steps through the program of each goal, splitting, unfolding and inducting on demand. -/
elab "lawful_run" : tactic => lawfulRun 64

/-- Closes a goal about extracted code without help, or fails. See the module documentation. -/
macro "lawful_auto" : tactic => `(tactic| (intros; (try lawful_wp) <;> (try lawful_unfold_top) <;> lawful_run <;>
  lawful_finish))

end LawfulCheck
