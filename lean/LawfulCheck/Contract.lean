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
contract under `ns` has a theorem `holds` of the statement of a law (`law%`), with Lean's standard
axioms. Once proved, `contract_spec% c` states it as a step spec of its first call: if `c args`
is `do let r ← f xs; k r`, the spec is `f xs ⦃ r => k r = ok true ⦄`, under the same hypotheses.
A precondition comes first (`if !p { return true; }`) and is one more hypothesis; when it is
computed by a call `x ← g ys`, the hypothesis is `g ys ⦃ x => p x ⦄` and the spec is of the first
call after it.
`cargo lawful` writes it with `@[step]` after each contract, so that the proofs of the trait laws and of the
other contracts step over the call with it.
-/

open Lean Meta Elab Term Command

namespace LawfulCheck

open Aeneas Aeneas.Std Result in
/-- A program `m` that returns `ok v`: `m` satisfies `⦃ r => r = v ⦄`. -/
theorem spec_of_eq_ok {α : Type _} {m : Result α} {v : α}
    (h : m = ok v) : m ⦃ r => r = v ⦄ := by
  simp [h]

open Aeneas Aeneas.Std Result in
/-- A program `do let r ← m; k r` that returns `v`: `m` returns an `r` for which `k r` returns `v`. -/
theorem spec_of_bind_eq {α β : Type _} {m : Result α} {k : α → Result β} {v : β}
    (h : (do let r ← m; k r) = ok v) : m ⦃ r => k r = ok v ⦄ := by
  cases m using Result.cases <;> simp_all

open Aeneas Aeneas.Std Result in
/-- Peels a pure precondition `if p then ok true else rest` when `¬p`. -/
theorem eq_of_ite_neg {p : Prop} [Decidable p] {rest : Result Bool}
    (h : (if p then ok true else rest) = ok true) (hp : ¬p) : rest = ok true := by
  rwa [ite_eq_right hp] at h

open Aeneas Aeneas.Std Result in
/-- Peels a pure precondition `if ¬q then ok true else rest` when `q`. -/
theorem eq_of_ite_not {q : Prop} [Decidable q] {rest : Result Bool}
    (h : (if ¬q then ok true else rest) = ok true) (hq : q) : rest = ok true := by
  rwa [ite_eq_right (not_not.mpr hq)] at h

open Aeneas Aeneas.Std Result in
/-- Peels a pure precondition `if p then rest else ok true` when `p`. -/
theorem eq_of_ite_pos {p : Prop} [Decidable p] {rest : Result Bool}
    (h : (if p then rest else ok true) = ok true) (hp : p) : rest = ok true := by
  rwa [ite_eq_left hp] at h

open Aeneas Aeneas.Std Result in
/-- Peels a pre-call snapshot or setup bind `do let x ← m; k x` when `m = ok v`. -/
theorem eq_of_bind_ok {α β : Type _} {m : Result α} {k : α → Result β} {v : α} {w : β}
    (h : (do let x ← m; k x) = ok w) (hm : m = ok v) : k v = ok w := by
  simpa [hm] using h

open Aeneas Aeneas.Std Result in
/-- A contract with a precondition `p` (`if !p { return true; }`) that returns `true`, where `p` holds. -/
theorem spec_of_ite_neg {p : Prop} [Decidable p] {α : Type _} {m : Result α} {k : α → Result Bool}
    (h : (if p then ok true else (do let r ← m; k r)) = ok true) (hp : ¬p) :
    m ⦃ r => k r = ok true ⦄ :=
  spec_of_bind_eq (eq_of_ite_neg h hp)

open Aeneas Aeneas.Std Result in
/-- A contract with a precondition `q` (`if !q { return true; }`, which Aeneas writes as `if ¬q`)
that returns `true`, where `q` holds. -/
theorem spec_of_ite_not {q : Prop} [Decidable q] {α : Type _} {m : Result α} {k : α → Result Bool}
    (h : (if ¬q then ok true else (do let r ← m; k r)) = ok true) (hq : q) :
    m ⦃ r => k r = ok true ⦄ :=
  spec_of_bind_eq (eq_of_ite_not h hq)

open Aeneas Aeneas.Std Result in
/-- A contract with a precondition `p` (`if p { ... } else { true }`) that returns `true`, where `p` holds. -/
theorem spec_of_ite_pos {p : Prop} [Decidable p] {α : Type _} {m : Result α} {k : α → Result Bool}
    (h : (if p then (do let r ← m; k r) else ok true) = ok true) (hp : p) :
    m ⦃ r => k r = ok true ⦄ :=
  spec_of_bind_eq (eq_of_ite_pos h hp)

open Aeneas Aeneas.Std Result in
/-- A contract whose precondition `q x` is computed by a call `x ← m` (`if !q(x) { return true; }`), where
`m` returns an `x` with `q x`: the rest of the contract returns `true`. -/
theorem eq_of_guard_not {β : Type _} {m : Result β} {q : β → Prop} [∀ x, Decidable (q x)]
    {rest : Result Bool} (h : (do let x ← m; if ¬q x then ok true else rest) = ok true)
    (hm : m ⦃ x => q x ⦄) : rest = ok true := by
  obtain ⟨x, hx, hq⟩ := LawfulCheck.exists_of_spec hm
  simpa [hx, hq] using h

open Aeneas Aeneas.Std Result in
/-- As `eq_of_guard_not`, for `if c x { return true; }`. -/
theorem eq_of_guard_neg {β : Type _} {m : Result β} {c : β → Prop} [∀ x, Decidable (c x)]
    {rest : Result Bool} (h : (do let x ← m; if c x then ok true else rest) = ok true)
    (hm : m ⦃ x => ¬c x ⦄) : rest = ok true := by
  obtain ⟨x, hx, hc⟩ := LawfulCheck.exists_of_spec hm
  simpa [hx, hc] using h

open Aeneas Aeneas.Std Result in
/-- As `eq_of_guard_not`, for `if c x { ... } else { true }`. -/
theorem eq_of_guard_pos {β : Type _} {m : Result β} {c : β → Prop} [∀ x, Decidable (c x)]
    {rest : Result Bool} (h : (do let x ← m; if c x then rest else ok true) = ok true)
    (hm : m ⦃ x => c x ⦄) : rest = ok true := by
  obtain ⟨x, hx, hc⟩ := LawfulCheck.exists_of_spec hm
  simpa [hx, hc] using h

end LawfulCheck

namespace LawCheck

/-- Whether `n` is a contract: a definition whose last name component starts with `contract_`.
The loop of a contract, which Aeneas names `<contract>_loop`, is not one. -/
def isContract (env : Environment) (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "contract_" && !s.endsWith "_loop" && !n.isInternal &&
      !env.isProjectionFn n && (env.find? n).any (·.isDefinition)
  | _ => false

/-- The contracts under the namespace `ns`, by name. -/
def contracts (ns : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let cs := env.constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n && isContract env n then acc.push n else acc
  return cs.qsort (·.toString < ·.toString)

/-- `#check_contracts ns`: every contract under `ns` has a theorem `holds` of `law%`. -/
elab "#check_contracts " ns:ident : command => do
  let cs ← contracts ns.getId
  for c in cs do
    let info ← getConstInfo c
    checkHolds (c ++ `holds) info.levelParams (← liftTermElabM (statement c)) m!"law% {c}"
  logInfo m!"checked the contracts {cs.toList.map (·.toString)}"

/-- The first call and the rest of a program `do let r ← m; k r`. -/
def bindParts? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Aeneas.Std.bind 4 then some (e.getArg! 2, e.getArg! 3)
  else none

/-- Whether `e` is `ok true`. -/
def isOkTrue (e : Expr) : Bool :=
  e.isAppOfArity ``Aeneas.Std.Result.ok 2 && e.appArg!.isConstOf ``Bool.true

/-- Target method suffix hinted by a contract name `contract_<target>`. -/
def contractTargetHint (c : Name) : Option String :=
  match c with
  | .str _ s =>
    if s.startsWith "contract_" then
      let rest := (s.drop 9).toString
      if rest.isEmpty then none else some rest
    else none
  | _ => none

/-- Whether a call expression `m` names a function matching `suffix` (from `contract_<suffix>`). -/
def callMatchesSuffix (m : Expr) (suffix : String) : Bool :=
  match m.getAppFn with
  | .const fn _ =>
    match fn with
    | .str _ last => last == suffix || suffix.endsWith ("_" ++ last) || last.endsWith ("_" ++ suffix)
    | _ => false
  | _ => false

/-- Whether `m` is a `Clone::clone` snapshot call. -/
def isCloneCall (m : Expr) : Bool :=
  match m.getAppFn with
  | .const fn _ =>
    match fn with
    | .str _ "clone" => true
    | _ => false
  | _ => false

/-- Whether `e` has a bind inside its body matching `suffix` (after guards/binds). -/
partial def hasTargetBind (e : Expr) (suffix : String) : Bool :=
  let e := e.headBeta
  if e.isAppOfArity ``ite 5 then
    hasTargetBind (e.getArg! 3) suffix || hasTargetBind (e.getArg! 4) suffix
  else if let some (m, k) := bindParts? e then
    if callMatchesSuffix m suffix then true
    else
      match k with
      | .lam _ _ b _ => hasTargetBind b suffix
      | _ => false
  else false

/-- Peel chained pure preconditions, call-computed preconditions, and pre-call snapshot/setup
binds (such as `Clone::clone` or setup calls before a bind matching `targetHint?`) until the
target method call `do let r ← m; k r`, returning the resulting WP step spec expression. -/
partial def peelContract (label : MessageData) (e rhs : Expr) (targetHint? : Option String)
    (fuel : Nat := 16) : MetaM Expr := do
  if fuel == 0 then throwError "{label}: exceeded precondition/snapshot nesting limit"
  let e := e.headBeta
  -- 0. Zeta-reduce pure local `let` bindings (e.g., `let i := Vec.len xs; if i != 1 ...`).
  if let .letE _ _ v b _ := e then
    return ← peelContract label (b.instantiate1 v) rhs targetHint? (fuel - 1)
  -- 1. Pure `if` precondition.
  if e.isAppOfArity ``ite 5 then
    let p := e.getArg! 1
    let neg := if p.isAppOfArity ``Not 1 then p.appArg! else mkNot p
    let (pre, rest) ←
      if isOkTrue (e.getArg! 3) then pure (neg, e.getArg! 4)
      else if isOkTrue (e.getArg! 4) then pure (p, e.getArg! 3)
      else throwError "{label} does not start with a precondition or a call"
    let inner ← peelContract label rest rhs targetHint? (fuel - 1)
    return mkForall `pre .default pre inner
  -- 2. Monadic bind: call-computed guard, pre-call snapshot/setup, or target call.
  let some (m, k) := bindParts? e | do
    -- Tail call returning `Result Bool` directly (e.g. `batches.is_whole()`).
    let some α ← resultOf? (← inferType e) | throwError "{label} does not reach a target call"
    let post ← withLocalDeclD `r α fun r => do
      let okR ← mkAppOptM ``Aeneas.Std.Result.ok #[α, r]
      mkLambdaFVars #[r] (← mkEq okR rhs)
    return ← mkAppOptM ``Aeneas.Std.WP.spec #[α, e, post]
  let some α ← resultOf? (← inferType m) | throwError "call in {label} is not a program"
  -- 2a. Call-computed precondition: `do let x ← m; if (¬)q x then ok true else rest`
  let guard? ← withLocalDeclD `x α fun x => do
    let b := (k.beta #[x]).headBeta
    unless b.isAppOfArity ``ite 5 do return none
    let cond := b.getArg! 1
    let (go, rest) ←
      if isOkTrue (b.getArg! 3) then
        pure (if cond.isAppOfArity ``Not 1 then cond.appArg! else mkNot cond, b.getArg! 4)
      else if isOkTrue (b.getArg! 4) then pure (cond, b.getArg! 3)
      else return none
    if rest.containsFVar x.fvarId! then return none
    -- Only treat as a guard if `rest` still reaches another call/guard/let.
    let restHead := rest.headBeta
    unless (bindParts? restHead).isSome || restHead.isAppOfArity ``ite 5 || restHead.isLet do
      return none
    let hm ← mkAppM ``Aeneas.Std.WP.spec #[m, ← mkLambdaFVars #[x] go]
    return some (hm, rest)
  if let some (hm, rest) := guard? then
    let inner ← peelContract label rest rhs targetHint? (fuel - 1)
    return mkForall `pre .default hm inner
  -- 2b. Pre-call snapshot (`clone`) or setup bind before a target-named call.
  let shouldPeelSnapshot : Bool :=
    match k with
    | .lam _ _ b _ =>
      let hasNext := (bindParts? b.headBeta).isSome || b.headBeta.isAppOfArity ``ite 5
      let cloneSnap := isCloneCall m && hasNext
      let namedSnap := match targetHint? with
        | some suffix => !callMatchesSuffix m suffix && hasTargetBind b suffix
        | none => false
      cloneSnap || namedSnap
    | _ => false
  if shouldPeelSnapshot then
    return ← withLocalDeclD `snap α fun v => do
      let okV ← mkAppOptM ``Aeneas.Std.Result.ok #[α, v]
      let eqM ← mkEq m okV
      let inner ← peelContract label (k.beta #[v]) rhs targetHint? (fuel - 1)
      mkForallFVars #[v] (mkForall `hsnap .default eqM inner)
  -- 2c. Target call: `m ⦃ r => k r = rhs ⦄`.
  let post ← withLocalDeclD `r α fun r => do
    mkLambdaFVars #[r] (← mkEq (k.beta #[r]) rhs)
  mkAppOptM ``Aeneas.Std.WP.spec #[α, m, post]

/-- The step spec of the target call of the contract `c`, over the universe parameters of `c`.
Supports chained pure/call-computed preconditions and pre-call snapshot/setup binds. -/
def contractSpec (c : Name) : MetaM Expr := do
  forallTelescope (← statement c) fun xs body => do
    let some (_, lhs, rhs) := body.eq? | throwError "{c} does not state an equation"
    let some e ← unfoldDefinition? lhs | throwError "cannot unfold {c}"
    let spec ← peelContract m!"{c}" e rhs (contractTargetHint c)
    mkForallFVars xs spec

/-- The step spec of a `Lawful*` trait method contract `trait_law` for implementation `inst`. -/
def implContractSpec (inst trait_law : Name) : MetaM Expr := do
  forallTelescope (← lawStatement inst trait_law) fun xs body => do
    let some (_, lhs, rhs) := body.eq? | throwError "{inst}.{trait_law} does not state an equation"
    let some e ← unfoldDefinition? lhs | throwError "cannot unfold {inst}.{trait_law}"
    let spec ← peelContract m!"{inst}.{trait_law}" e rhs (contractTargetHint trait_law)
    mkForallFVars xs spec

/-- `contract_spec% c`: the step spec of the target call of the contract `c`. -/
elab "contract_spec% " c:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  let info ← getConstInfo c
  let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  return (← contractSpec c).instantiateLevelParams info.levelParams levels

/-- `impl_contract_spec% inst contract_method`: the step spec of a `Lawful*` trait method
contract on implementation `inst`. -/
elab "impl_contract_spec% " inst:ident trait_law:ident : term => do
  let inst ← realizeGlobalConstNoOverloadWithInfo inst
  let info ← getConstInfo inst
  let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  return (← implContractSpec inst trait_law.getId).instantiateLevelParams info.levelParams levels

/-- `#lawful_contracts ns`: the contracts under `ns` and whether `contract_spec%` states a spec of
each, as one line of JSON after `lawful contracts: `. It checks nothing. -/
elab "#lawful_contracts " ns:ident : command => do
  let mut entries : Array Json := #[]
  for c in ← contracts ns.getId do
    let spec ← liftTermElabM do
      try discard <| contractSpec c; pure true catch _ => pure false
    entries := entries.push <| Json.mkObj [("contract", toJson c.toString), ("spec", toJson spec)]
  logInfo m!"lawful contracts: {(Json.arr entries).compress}"

end LawCheck

open Lean Elab Tactic Meta in
/-- Proves `contract_spec% c` (or `impl_contract_spec% inst law`) from `*.holds`.
Introduces the parameters of `h` in order first (so later snapshot variables of the same type
cannot shadow original arguments), then peels arbitrary chains of pure preconditions,
call-computed preconditions, and pre-call snapshot/setup binds. -/
elab "contract_spec_of " h:ident : tactic => withMainContext do
  let hTy ←
    if let some ldecl := (← getLCtx).findFromUserName? h.getId then
      pure ldecl.type
    else
      let hName ← realizeGlobalConstNoOverloadWithInfo h
      pure (← getConstInfo hName).type
  let arity ← forallTelescope hTy fun xs _ => pure xs.size
  let mut argNames : Array (TSyntax `ident) := #[]
  for i in [0:arity] do
    argNames := argNames.push (mkIdent (Name.mkSimple s!"_arg_{i}"))
  for a in argNames do
    evalTactic (← `(tactic| intro $a:ident))
  evalTactic (← `(tactic| have _h := $h:ident $argNames*))
  evalTactic (← `(tactic| intros))
  evalTactic (← `(tactic|
    repeat (first
      | replace _h := LawfulCheck.eq_of_ite_not _h (by assumption)
      | replace _h := LawfulCheck.eq_of_ite_neg _h (by assumption)
      | replace _h := LawfulCheck.eq_of_ite_pos _h (by assumption)
      | replace _h := LawfulCheck.eq_of_guard_not _h (by assumption)
      | replace _h := LawfulCheck.eq_of_guard_neg _h (by assumption)
      | replace _h := LawfulCheck.eq_of_guard_pos _h (by assumption)
      | replace _h := LawfulCheck.eq_of_bind_ok _h (by assumption))))
  evalTactic (← `(tactic| first
    | exact LawfulCheck.spec_of_bind_eq _h
    | (simp [_h])))
