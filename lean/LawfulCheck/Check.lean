import Aeneas
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # Checking the laws of a Rust module and the trait laws of trait implementations

Trusted, and independent of the code under proof. A law is a Rust function that returns
`bool`, extracted by Aeneas to a definition returning `Result Bool`. `#check_laws ns` fails
unless every constant directly in the namespace `ns`, which is every function of the Rust module
`ns`, is such a definition `c` with a theorem `c.holds` that depends only on Lean's standard
axioms and states exactly:

> For all arguments of `c`: if, for every argument whose type is a structure (an extracted trait
> implementation), each field that is a function into `Result` returns `ok` on every input, then
> `c` applied to the arguments returns `ok true`.

The hypotheses, one per such field, say only that the trait implementations do not panic or
loop. Each is stated as the spec `∀ x, f x ⦃ _ => True ⦄`, which holds exactly when `f x` returns
`ok`, so that Aeneas's `step*` can use it. They include the fields of a field that is itself a structure, which is how an
implementation carries those of its parent and associated traits. A field this check does not
recognise as a function into `Result` only drops a hypothesis, which makes the statement
stronger. `law% c` writes the statement for a `holds` theorem; the check computes it again, so
`law%` need not be trusted.

## Model bindings

With an explicit binding the checker checks the extracted law applied to the named
environment, universally quantified over its remaining input. It accepts no extra
hypotheses. The choice of environment and its fidelity are trusted.

## Assumed traits

That every function of an implementation returns on every input is often false: a function may panic
outside its domain, and a law about every such implementation then says nothing of the real one.
A trait whose name starts with `Assumed` states instead what the laws assume. For an argument that
implements it, the hypotheses are its trait laws (defined below) and that its constants and those of its
parent and associated traits return, as a Rust constant that panics does not compile. They grant nothing
else about its functions, or about those of the traits it requires:

> For each trait law `law` of the assumed trait `T` and all arguments of the trait law, under the hypotheses for
> those among them whose type is a structure: `T.law.default` applied to the implementation and the
> arguments returns `ok true`.

Nothing here checks that an implementation satisfies the trait laws: a law about it should say so.

## Trait laws of trait implementations

A lawful trait is a Rust trait whose name starts with `Lawful`, extracted to a structure. Its
trait laws are its provided methods that return `bool` and that no other provided method of a lawful
trait calls: Aeneas extracts the body of the provided
method `law` of the trait `T` to `T.law.default`, which takes the implementation, and every
implementation to a definition of the structure. A required method has no such default and is
not a trait law. A provided method that another one calls is a term of that trait law, not a trait law: an
implementation may override it, and the trait law's theorem is then about the override. `#check_lawful ns` fails unless some definition under the namespace `ns` implements
a lawful trait, and every such definition `inst`, for every trait law of its trait, leaves the trait law's
field at its default and has a theorem `inst.law.holds` that depends only on Lean's standard
axioms and states exactly:

> For all parameters of `inst` and all arguments of the trait law, under the hypotheses above for
> those among them whose type is a structure: `T.law.default` applied to `inst` and the
> arguments returns `ok true`.

An implementation that overrides a trait law is rejected, since its theorem would no longer be about
the trait law of the trait. A definition counts as an implementation if its type ends in the trait's
structure, so one written in Lean must also satisfy the trait laws. `lawful% inst law` writes the
statement; the check computes it again.
-/

open Lean Meta Elab Term Command

namespace LawCheck

/-- `α` if `ty` is `Result α`, unfolding reducible definitions such as `RustM`. -/
def resultOf? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``Aeneas.Std.Result 1 then return some ty.appArg! else return none

/-- Whether the name of the structure `T` starts with `pre`. -/
def hasPrefix (env : Environment) (pre : String) (T : Name) : Bool :=
  match T with
  | .str _ last => isStructure env T && last.startsWith pre
  | _ => false

/-- Whether the name of the structure `T` says it is a lawful trait. -/
def isLawfulName (env : Environment) (T : Name) : Bool := hasPrefix env "Lawful" T

/-- Whether the name of the structure `T` says it is an assumed trait. -/
def isAssumedName (env : Environment) (T : Name) : Bool := hasPrefix env "Assumed" T

/-- Whether the default of another provided method of a lawful or an assumed trait calls the method
`law` of the trait `T`. -/
def isCalled (env : Environment) (T trait_law : Name) : Bool :=
  env.constants.fold (init := false) fun acc n info =>
    acc || match n with
      | .str (.str U other) "default" =>
        (U != T || other != trait_law.toString) && (isLawfulName env U || isAssumedName env U)
          && info.value?.any (·.getUsedConstantsAsSet.contains (T ++ trait_law))
      | _ => false

/-- The trait laws of the trait `T`: its methods that have a default `T.law.default` returning
`Result Bool`, and that the default of no other method of such a trait calls. -/
def trait_laws (T : Name) : MetaM (Array Name) := do
  let env ← getEnv
  (getStructureFields env T).filterM fun trait_law => do
    let some default := env.find? (T ++ trait_law ++ `default) | return false
    if isCalled env T trait_law then return false
    forallTelescope default.type fun _ body =>
      return (← resultOf? body) == some (Lean.mkConst ``Bool)

mutual

/-- For an argument `x` whose type is a structure: for each field that is a function into
`Result`, the hypothesis that it returns `ok` on every input, stated as the spec
`∀ inputs, f inputs ⦃ _ => True ⦄`, and the same for each field that is itself a structure (the
implementation of a parent or associated trait). With `constants`, only for the fields without
inputs. If the structure is an assumed trait, its trait laws instead, and its constants. -/
partial def returns (x : Expr) (constants := false) : MetaM (Array Expr) := do
  let .const S _ := (← whnfR (← inferType x)).getAppFn | return #[]
  let env ← getEnv
  unless isStructure env S do return #[]
  let assumed := isAssumedName env S
  let mut hyps := #[]
  for field in getStructureFields env S do
    let f ← mkProjection x field
    let hyp? ← forallTelescope (← inferType f) fun inputs body => do
      let some α ← resultOf? body | return none
      if (constants || assumed) && !inputs.isEmpty then return some none
      let post := mkLambda `_ .default α (mkConst ``True)
      return some (some (← mkForallFVars inputs
        (← mkAppOptM ``Aeneas.Std.WP.spec #[α, mkAppN f inputs, post])))
    match hyp? with
    | some (some hyp) => hyps := hyps.push hyp
    | some none => pure ()
    | none => hyps := hyps ++ (← returns f (constants || assumed))
  if assumed && !constants then
    for trait_law in ← trait_laws S do
      let run ← mkAppM (S ++ trait_law ++ `default) #[x]
      hyps := hyps.push (← forallTelescope (← inferType run) fun args _ =>
        holdsFor args (mkAppN run args))
  return hyps

/-- For all `args`: if the trait implementations among them return, then `run` is `ok true`. -/
partial def holdsFor (args : Array Expr) (run : Expr) : MetaM Expr := do
  let hyps ← args.foldlM (fun hyps x => return hyps ++ (← returns x)) #[]
  let isTrue ← mkEq run
    (← mkAppOptM ``Aeneas.Std.Result.ok #[mkConst ``Bool, mkConst ``Bool.true])
  mkForallFVars args (← hyps.foldrM (fun h acc => mkArrow h acc) isTrue)

end

/-- The statement of the law `c`, over the universe parameters of `c`. -/
def statement (c : Name) : MetaM Expr := do
  let info ← getConstInfo c
  forallTelescope info.type fun args body => do
    unless (← resultOf? body) == some (Lean.mkConst ``Bool) do
      throwError "law {c} does not return `Result Bool`"
    holdsFor args (mkAppN (mkConst c (info.levelParams.map mkLevelParam)) args)

/-- `law% c`: the statement of the law `c`, for writing its `holds` theorem. -/
elab "law% " c:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  let info ← getConstInfo c
  let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  return (← statement c).instantiateLevelParams info.levelParams levels

/-- The ways to read the universe parameters `ours` of a theorem as the parameters `theirs` of its
law, one to one: by position, and by name when `ours` names the same parameters. Lean names the
universes of a theorem stated with `law%` in the order they occur in the statement, while a
law with ten or more lists them as `u_1, u_10, u_2, ...`, so neither reading alone always
applies; either states the law for every universe. -/
def renamings (ours theirs : List Name) : List (List Level) :=
  let byPosition := theirs.map mkLevelParam
  if ours.all theirs.contains && theirs.all ours.contains then
    [byPosition, ours.map mkLevelParam]
  else [byPosition]

/-- Fails unless `holds` is a theorem that states `expected`, written over the universe parameters
`params` and called `stated` in errors, and depends only on Lean's standard axioms. -/
def checkHolds (holds : Name) (params : List Name) (expected : Expr) (stated : MessageData) :
    CommandElabM Unit := do
  let some (.thmInfo proof) := (← getEnv).find? holds | throwError "no theorem {holds}"
  unless proof.levelParams.length == params.length &&
      (renamings proof.levelParams params).any
        (fun names => proof.type.instantiateLevelParams proof.levelParams names == expected) do
    throwError "{holds} does not state `{stated}`"
  for ax in ← collectAxioms holds do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      -- `native_decide` and `bv_decide` trust the compiler: the axiom is theirs.
      let native := [`Lean.ofReduceBool, `Lean.trustCompiler].contains ax ||
        ax.components.any (· == `_native)
      let advice := if native then
        " (native_decide and bv_decide add it: use decide, or prove the fact by its bits)" else ""
      throwError "{holds} depends on the axiom {ax}{advice}"

/-- Apply a closed model to the first explicit argument of the extracted law.
Only implicit type arguments may be inferred. Keep the whole input universal,
without adding any totality hypotheses about the model or the input. -/
def boundStatement (law model : Name) : MetaM Expr := do
  let info ← getConstInfo model
  unless info.isDefinition && info.levelParams.isEmpty do
    throwError "binding {model} must be a closed definition"
  let .const structureName _ := (← whnfR info.type).getAppFn
    | throwError "binding {model} must be an environment"
  let env ← getEnv
  unless isStructure env structureName do throwError "binding {model} must be an environment"
  let hasOperation ← (getStructureFields env structureName).anyM fun field => do
    let op ← mkProjection (Lean.mkConst model) field
    forallTelescope (← inferType op) fun args body => do
      return !args.isEmpty && (← resultOf? body).isSome
  unless hasOperation do throwError "binding {model} has no operation returning Result"
  let applied ← instantiateMVars (← mkAppM law #[Lean.mkConst model])
  if applied.hasMVar then throwError "binding {model} leaves unresolved arguments of {law}"
  forallTelescope (← inferType applied) fun args body => do
    unless args.size == 1 && (← resultOf? body) == some (Lean.mkConst ``Bool) do
      throwError "binding {model} must leave exactly one input to law {law}"
    let ok ← mkAppOptM ``Aeneas.Std.Result.ok #[Lean.mkConst ``Bool, Lean.mkConst ``Bool.true]
    mkForallFVars args (← mkEq (mkAppN applied args) ok)

elab "bound_law% " law:ident " using " model:ident : term => do
  boundStatement (← realizeGlobalConstNoOverloadWithInfo law) model.getId

declare_syntax_cat lawBinding
syntax ident " => " ident : lawBinding

/-- Check every law, optionally binding its environment to a named model.
The generated root names the bindings explicitly and rejects unused entries. -/
private def checkLaws (ns : Name) (pairs : Array (TSyntax `lawBinding)) : CommandElabM Unit := do
  let mut bindings : NameMap Name := {}
  for pair in pairs do
    let law := ns ++ pair.raw[0].getId
    if bindings.contains law then throwError "duplicate binding for {law}"
    bindings := bindings.insert law pair.raw[2].getId
  let env ← getEnv
  let laws := env.constants.fold (init := #[]) fun acc n _ =>
    if n.getPrefix == ns then acc.push n else acc
  let laws := laws.qsort (·.toString < ·.toString)
  if laws.isEmpty then throwError "no laws in {ns}"
  for c in laws do
    let info ← getConstInfo c
    unless info.isDefinition do throwError "law {c} is not a definition"
    if let some model := bindings.find? c then
      let expected ← liftTermElabM (boundStatement c model)
      checkHolds (c ++ `holds) [] expected m!"{c} with {model}"
      bindings := bindings.erase c
    else
      checkHolds (c ++ `holds) info.levelParams (← liftTermElabM (statement c)) m!"law% {c}"
  unless bindings.isEmpty do throwError "unused law bindings {bindings.toList.map Prod.fst}"
  logInfo m!"checked the laws {laws.toList.map (·.getString!)}\nof {ns}"

elab "#check_laws " ns:ident : command => checkLaws ns.getId #[]

elab "#check_laws " ns:ident " with " "[" pairs:lawBinding,* "]" : command =>
  checkLaws ns.getId pairs.getElems

/-- The lawful trait that the definition `inst` implements, if any: the structure its type ends
in, when the last component of that structure's name starts with `Lawful`. Projections of
structures are not implementations. -/
def lawfulTrait? (inst : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let some (.defnInfo info) := env.find? inst | return none
  if inst.isInternal || env.isProjectionFn inst then return none
  forallTelescope info.type fun _ body => do
    let .const T _ := (← whnfR body).getAppFn | return none
    let .str _ last := T | return none
    return if isStructure env T && last.startsWith "Lawful" then some T else none

/-- The statement of the trait law `law` for the implementation `inst`, over the universe parameters
of `inst`. Fails if `inst` does not use the trait's default for the trait law. -/
def lawStatement (inst trait_law : Name) : MetaM Expr := do
  let info ← getConstInfo inst
  let some T ← lawfulTrait? inst | throwError "{inst} does not implement a Lawful trait"
  unless (← trait_laws T).contains trait_law do throwError "{trait_law} is not a trait law of {T}"
  forallTelescope info.type fun params _ => do
    let impl := mkAppN (mkConst inst (info.levelParams.map mkLevelParam)) params
    let run ← instantiateMVars (← mkAppM (T ++ trait_law ++ `default) #[impl])
    unless ← isDefEq (← mkProjection impl trait_law) run do
      throwError "{inst} overrides the trait law {trait_law}"
    forallTelescope (← inferType run) fun args _ => holdsFor (params ++ args) (mkAppN run args)

/-- `lawful% inst law`: the statement of the trait law `law` for the trait implementation `inst`, for
writing its `holds` theorem. -/
elab "lawful% " inst:ident trait_law:ident : term => do
  let inst ← realizeGlobalConstNoOverloadWithInfo inst
  let info ← getConstInfo inst
  let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  return (← lawStatement inst trait_law.getId).instantiateLevelParams info.levelParams levels

/-- `#check_lawful ns`: checks every trait law of every implementation of a lawful trait under the
namespace `ns`, as described above, and lists them. -/
elab "#check_lawful " ns:ident : command => do
  let ns := ns.getId
  let names := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n then acc.push n else acc
  let mut checked := #[]
  for inst in names.qsort (·.toString < ·.toString) do
    let some T ← liftTermElabM (lawfulTrait? inst) | continue
    let trait_laws ← liftTermElabM (trait_laws T)
    for trait_law in trait_laws do
      checkHolds (inst ++ trait_law ++ `holds) (← getConstInfo inst).levelParams
        (← liftTermElabM (lawStatement inst trait_law)) m!"lawful% {inst} {trait_law}"
    checked := checked.push m!"{inst}\n  {trait_laws.toList}"
  if checked.isEmpty then throwError "no implementation of a Lawful trait under {ns}"
  logInfo (m!"checked the trait laws of\n" ++ MessageData.joinSep checked.toList "\n")

end LawCheck
