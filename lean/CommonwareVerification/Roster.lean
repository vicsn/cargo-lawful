import CommonwareVerification.Check

/-! # `#lawful_roster`

Prints, as one line of JSON, every implementation of a lawful trait under a namespace and the laws
`#check_lawful` requires of it, in the order `#check_lawful` checks them. `cargo lawful` writes the
`holds` theorems of new proofs from it. It checks nothing.
-/

open Lean Meta Elab Command

namespace ClaimCheck

/-- `#lawful_roster ns`: the implementations of lawful traits under `ns` and their laws, as JSON. -/
elab "#lawful_roster " ns:ident : command => do
  let ns := ns.getId
  let names := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n then acc.push n else acc
  let mut entries : Array Json := #[]
  for inst in names.qsort (·.toString < ·.toString) do
    let some T ← liftTermElabM (lawfulTrait? inst) | continue
    let laws ← liftTermElabM (laws T)
    entries := entries.push <| Json.mkObj [
      ("instance", toJson inst.toString),
      ("trait", toJson T.toString),
      ("laws", toJson (laws.map (·.toString)))]
  IO.println (Json.arr entries).compress

end ClaimCheck
