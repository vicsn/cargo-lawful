import Lean
import Lean.Util.ForEachExpr
import LawfulCheck.Check
import LawfulCheck.Coverage

/-! # Trusted dependencies of each law and lawful trait implementation

`#law_audit ns` and `#lawful_impl_audit root` inspect the extracted Lean environment and print
tab-separated tagged records for each law (or `Lawful*` trait implementation's trait law):

* `fn\t<item>\t<lean>\t<rust>\t<file>\t<lo>\t<hi>\t<calls>` — every extracted definition under
  the crate's root namespace that the item reaches through definition bodies (plus any `Assumed*`
  trait laws in its signature). The tag is type instead of fn for a definition of a type, such as
  a tuple struct.
* `assumed_trait\t<item>\t<trait>\t<trait_law>\t<rust>\t<file>\t<lo>\t<hi>` — each trait law of
  an `Assumed*` trait parameter in the item's signature.
* `external\t<item>\t<externals>\t<field>\t<rust>` — each field of the crate's `Externals`
  structure (from Aeneas `-abstract-externals`) accessed anywhere in the item's reachable bodies.
* `opaque_type\t<item>\t<lean>\t<rust>\t<file>\t<lo>\t<hi>` — each opaque type under the crate's
  root namespace reachable from the item's bodies or types.
* `opaque_fn\t<item>\t<lean>\t<rust>\t<file>\t<lo>\t<hi>` — each opaque non-type constant under
  the crate's root namespace reachable from the item's bodies or types.

This module reports and checks nothing, so it is not part of the trusted base.
-/

open Lean Meta Elab Command

namespace LawAudit

/-- Whether an expression is the type of a type constructor (`... → Sort u`). -/
def isTypeDecl : Expr → Bool
  | .forallE _ _ body _ => isTypeDecl body
  | .sort _ => true
  | _ => false

/-- Parse a doc comment into `rust\tfile\tlo\thi`, or empty fields when absent. -/
def docLocation (env : Environment) (c : Name) : IO String := do
  let some doc ← findDocString? env c | return "\t\t0\t0"
  return (LawCoverage.location doc).getD "\t\t0\t0"

/-- Extract the Rust path from a doc comment's first line (`[path]:` or `[path]`), if any. -/
def docRustPath (env : Environment) (c : Name) : IO String := do
  let some doc ← findDocString? env c | return ""
  let first := (doc.splitOn "\n").headD ""
  let parts := (first.splitOn "[").drop 1
  if !parts.isEmpty then
    let path : String := "[".intercalate parts
    let cut := if path.endsWith "]:" then 2 else if path.endsWith "]" then 1 else 0
    if cut > 0 then
      return (path.toList.take (path.length - cut)) |> String.ofList
  return ""

/-- Collect all `Externals` structure fields accessed via `.const` or `.proj` in `e`. -/
def externalFields (env : Environment) (extStruct : Name) (e : Expr) : IO NameSet := do
  if !isStructure env extStruct then return NameSet.empty
  let fields := getStructureFields env extStruct
  let ref ← IO.mkRef (NameSet.empty)
  e.forEach fun sub => do
    match sub with
    | .const n _ =>
      if n.getPrefix == extStruct then
        let field := n.updatePrefix .anonymous
        if fields.contains field then
          ref.modify fun s => s.insert field
    | .proj s idx _ =>
      if s == extStruct then
        if h : idx < fields.size then
          ref.modify fun s => s.insert fields[idx]
    | _ => pure ()
  ref.get

/-- Every constant under `root` reachable from `roots` through definition bodies. -/
partial def reachBodies (env : Environment) (blocks : NameMap (Array Name)) (root : Name)
    (roots : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := NameSet.empty
  let mut stack := #[]
  let mut out := #[]
  for r in roots do
    if !seen.contains r then
      seen := seen.insert r
      stack := stack.push r
      out := out.push r
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    let next := LawCoverage.uses env c ++
      (if LawCoverage.isMutual c then (blocks.get? c).getD #[] else #[])
    for d in next do
      if root.isPrefixOf d && !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
        out := out.push d
  return out

/-- Constants under `root` referenced in types of `reached` definitions and transitively through
inductive/structure declarations under `root`. -/
partial def reachTypes (env : Environment) (root : Name) (reached : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty
  let mut stack : Array Name := #[]
  let push (n : Name) (seen : NameSet) (stack : Array Name) :=
    if root.isPrefixOf n && !seen.contains n then (seen.insert n, stack.push n) else (seen, stack)
  for c in reached do
    match env.find? c with
    | some info =>
      for n in info.type.getUsedConstants do
        (seen, stack) := push n seen stack
      if let some val := info.value? then
        for n in val.getUsedConstants do
          (seen, stack) := push n seen stack
    | none => pure ()
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    match env.find? c with
    | some (.inductInfo ind) =>
      for n in ind.type.getUsedConstants do
        (seen, stack) := push n seen stack
      for ctor in ind.ctors do
        if let some ci := env.find? ctor then
          for n in ci.type.getUsedConstants do
            (seen, stack) := push n seen stack
    | some (.defnInfo d) =>
      for n in d.type.getUsedConstants do
        (seen, stack) := push n seen stack
    | some (.opaqueInfo o) =>
      for n in o.type.getUsedConstants do
        (seen, stack) := push n seen stack
    | some (.axiomInfo a) =>
      for n in a.type.getUsedConstants do
        (seen, stack) := push n seen stack
    | _ => pure ()
  return seen

/-- `Assumed*` trait structures appearing as parameters in `ty`. -/
def assumedTraitsIn (ty : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  forallTelescope ty fun args _ => do
    let mut seen : NameSet := NameSet.empty
    let mut out : Array Name := #[]
    for x in args do
      let .const S _ := (← whnfR (← inferType x)).getAppFn | continue
      if LawCheck.isAssumedName env S && !seen.contains S then
        seen := seen.insert S
        out := out.push S
    return out

/-- Collect all audit records for one item `label` with initial roots `roots` and signature `sig`. -/
def auditItemLines (root : Name) (blocks : NameMap (Array Name)) (label : String)
    (roots : Array Name) (sig : Expr) : CommandElabM (Array String) := do
  let env ← getEnv
  let mut lines : Array String := #[]
  let assumed ← liftTermElabM (assumedTraitsIn sig)
  let mut allRoots := roots
  for S in assumed do
    let tls ← liftTermElabM (LawCheck.trait_laws S)
    for tl in tls do
      let defName := S ++ tl ++ `default
      let loc ← docLocation env defName
      lines := lines.push s!"assumed_trait\t{label}\t{S}\t{tl}\t{loc}"
      allRoots := allRoots.push defName
  let reached := reachBodies env blocks root allRoots
  let mut rows := #[]
  let mut located := NameSet.empty
  for c in reached do
    let some (.defnInfo _) := env.find? c | continue
    let some doc ← findDocString? env c | continue
    let some loc := LawCoverage.location doc | continue
    rows := rows.push (c, loc)
    located := located.insert c
  for (c, loc) in rows do
    let calls := " ".intercalate ((LawCoverage.direct env root located c).map toString).toList
    -- Aeneas writes a tuple struct as a definition of a type: it is no function.
    let tag := if (env.find? c).any (fun info => isTypeDecl info.type) then "type" else "fn"
    lines := lines.push s!"{tag}\t{label}\t{c}\t{loc}\t{calls}"
  let extStruct := root ++ `Externals
  let mut usedExt : NameSet := NameSet.empty
  for c in reached do
    if let some info := env.find? c then
      if let some val := info.value? then
        for f in ← externalFields env extStruct val do
          usedExt := usedExt.insert f
  for f in usedExt.toList.mergeSort (·.toString < ·.toString) do
    let rust ← docRustPath env (extStruct ++ f)
    lines := lines.push s!"external\t{label}\t{extStruct}\t{f}\t{rust}"
  let typed := reachTypes env root reached
  let mut opaques : Array Name := #[]
  for c in typed do
    match env.find? c with
    | some (.opaqueInfo _) | some (.axiomInfo _) => opaques := opaques.push c
    | _ => pure ()
  for c in opaques.qsort (·.toString < ·.toString) do
    let some info := env.find? c | continue
    let kind := if isTypeDecl info.type then "opaque_type" else "opaque_fn"
    let loc ← docLocation env c
    lines := lines.push s!"{kind}\t{label}\t{c}\t{loc}"
  return lines

def auditItem (root : Name) (blocks : NameMap (Array Name)) (label : String)
    (roots : Array Name) (sig : Expr) : CommandElabM Unit := do
  for line in ← auditItemLines root blocks label roots sig do
    IO.println line

def auditLawModule (ns : Name) : CommandElabM (Nat × Array String) := do
  let env ← getEnv
  let root := ns.getRoot
  let laws := env.constants.fold (init := #[]) fun acc n info =>
    match info with
    | .defnInfo _ => if n.getPrefix == ns then acc.push n else acc
    | _ => acc
  let laws := laws.qsort (·.toString < ·.toString)
  let blocks := LawCoverage.projections env root
  let mut lines : Array String := #[]
  for law in laws do
    let some (.defnInfo d) := env.find? law | continue
    lines := lines ++ (← auditItemLines root blocks law.getString! #[law] d.type)
  return (laws.size, lines)

elab "#law_audit " ns:ident : command => do
  let (count, lines) ← auditLawModule ns.getId
  for line in lines do
    IO.println line
  logInfo m!"audited {count} laws of {ns.getId}"

elab "#lawful_impl_audit " rootIdent:ident : command => do
  let root := rootIdent.getId
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if root.isPrefixOf n then acc.push n else acc
  let blocks := LawCoverage.projections env root
  let mut count : Nat := 0
  for inst in names.qsort (·.toString < ·.toString) do
    let some T ← liftTermElabM (LawCheck.lawfulTrait? inst) | continue
    let tls ← liftTermElabM (LawCheck.trait_laws T)
    let some (.defnInfo d) := env.find? inst | continue
    for tl in tls do
      let defName := T ++ tl ++ `default
      let sig := match env.find? defName with
        | some info => info.type
        | none => d.type
      auditItem root blocks s!"{inst}.{tl}" #[inst, defName] sig
      count := count + 1
  logInfo m!"audited {count} trait laws of {root}"

end LawAudit
