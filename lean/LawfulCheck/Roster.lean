import LawfulCheck.Check

/-! # `#lawful_roster`

Logs, as one line of JSON after `lawful roster: `, every implementation of a lawful trait under
a namespace and the trait laws `#check_lawful` requires of it. `cargo lawful` writes the `holds`
theorems of new proofs from it, and reports each implementation. It checks nothing.
-/

open Lean Meta Elab Command

namespace LawCheck

/-- `#lawful_roster ns`: the implementations of lawful traits under `ns` and their trait laws, as JSON. -/
elab "#lawful_roster " ns:ident : command => do
  let ns := ns.getId
  let names := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n then acc.push n else acc
  let mut entries : Array Json := #[]
  for inst in names.qsort (·.toString < ·.toString) do
    let some T ← liftTermElabM (lawfulTrait? inst) | continue
    let trait_laws ← liftTermElabM (trait_laws T)
    entries := entries.push <| Json.mkObj [
      ("instance", toJson inst.toString),
      ("trait", toJson T.toString),
      ("trait_laws", toJson (trait_laws.map (·.toString)))]
  logInfo m!"lawful roster: {(Json.arr entries).compress}"

end LawCheck
