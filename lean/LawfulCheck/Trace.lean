import Lean

/-! # What a definition reaches, and where Aeneas found it

What `Audit` shares to follow the bodies of the extracted definitions under the root namespace of
a crate: the constants that a definition uses, the blocks of mutually recursive definitions,
and the Rust path, source file and lines that Aeneas records in a doc comment. A constant that
has no such doc comment (such as the auxiliary definition of a block of mutually recursive
definitions) is looked through, to the constants it uses.

It reports and checks nothing, so it is not part of the trusted base.
-/

open Lean Elab Command

namespace LawTrace

/-- The constants that the definition `c` uses, or none if `c` is not a definition. -/
def uses (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.defnInfo d) => d.value.getUsedConstants
  | some (.opaqueInfo d) => d.value.getUsedConstants
  | _ => #[]

/-- Whether `c` is the auxiliary definition that a block of mutually recursive definitions is
compiled to. Its body holds every function of the block, which are defined as projections of it,
so a call reaches the others only through it. -/
def isMutual (c : Name) : Bool :=
  match c with
  | .str _ "mutual" => true
  | _ => false

/-- For each mutual block under `root`, the definitions that project it. -/
def projections (env : Environment) (root : Name) : NameMap (Array Name) :=
  env.constants.fold (init := {}) fun acc n info =>
    match info with
    | .defnInfo d =>
      if root.isPrefixOf n && !isMutual n then
        d.value.getUsedConstants.foldl (init := acc) fun acc m =>
          if isMutual m then acc.insert m (((acc.get? m).getD #[]).push n) else acc
      else acc
    | _ => acc

/-- The constants of `located` that `c` uses directly, looking through the constants under `root`
that are not in `located`. -/
partial def direct (env : Environment) (root : Name) (located : NameSet) (c : Name) :
    Array Name := Id.run do
  let mut seen : NameSet := NameSet.empty.insert c
  let mut stack := #[c]
  let mut out := #[]
  while h : stack.size > 0 do
    let d := stack[stack.size - 1]
    stack := stack.pop
    for e in uses env d do
      if root.isPrefixOf e && !seen.contains e then
        seen := seen.insert e
        if located.contains e then out := out.push e else stack := stack.push e
  return out.qsort (·.toString < ·.toString)

/-- The Rust path, source file and lines of a doc comment Aeneas wrote, as tab-separated fields:
`[path]:` or `[path]` on the first line and `Source: 'file', lines a:b-c:d` after it. -/
def location (doc : String) : Option String := do
  let first := (doc.splitOn "\n").headD ""
  let path : String := (first.splitOn "[").drop 1 |> "[".intercalate
  let cut := if path.endsWith "]:" then 2 else 1
  let path := (path.toList.take (path.length - cut)) |> String.ofList
  let source := (doc.splitOn "Source: '").getD 1 ""
  guard (!path.isEmpty && !source.isEmpty)
  let file := (source.splitOn "'").headD ""
  let lines := ((source.splitOn "lines ").getD 1 "").takeWhile (fun c => c != '\n' && c != ' ') |>.toString
  let start := (lines.splitOn ":").headD ""
  let stop := ((lines.splitOn "-").getD 1 "").splitOn ":" |>.headD ""
  return s!"{path}\t{file}\t{start}\t{stop}"

end LawTrace
