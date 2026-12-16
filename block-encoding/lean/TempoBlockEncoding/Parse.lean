module

public import TempoBlockEncoding.Gen.Funs

/-! # The RLP header grammar as a function on lists

`parse` reads the header of the item at the start of a list of bytes, as alloy's `Header::decode`
(`Header.lean`) does. Ported from `verification/rlp` of the Commonware monorepo. Checked; nothing
here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace tempo_consensus.proofs

/-- The big-endian value of a list of bytes. -/
def beNat (l : List U8) : Nat := l.foldl (fun acc b => acc * 256 + b.val) 0

/-- A long header's length of `k` bytes, read from `rest`: no leading zero, at least 56, within
`usize`, and held by the input after it. -/
def long (list : Bool) (k : Nat) (rest : List U8) : Option (Bool × Nat × Nat) :=
  if rest.length < k then none
  else if (rest.headD 0#u8).val = 0 then none
  else
    let n := beNat (rest.take k)
    if n < 56 ∨ Usize.max < n ∨ rest.length - k < n then none
    else some (list, n, 1 + k)

/-- The header of the item at the start of `l`: whether it is a list, the length of its payload
and the length of the header itself (zero for a byte below `0x80`, which is its own encoding).
`none` when the start of `l` is not a canonical header or `l` does not hold the payload. -/
def parse (l : List U8) : Option (Bool × Nat × Nat) :=
  match l with
  | [] => none
  | b :: rest =>
    if b.val < 0x80 then some (false, 1, 0)
    else if b.val < 0xb8 then
      let n := b.val - 0x80
      if rest.length < n then none
      else if n = 1 ∧ (rest.headD 0#u8).val < 0x80 then none
      else some (false, n, 1)
    else if b.val < 0xc0 then long false (b.val - 0xb7) rest
    else if b.val < 0xf8 then
      let n := b.val - 0xc0
      if rest.length < n then none else some (true, n, 1)
    else long true (b.val - 0xf7) rest

end tempo_consensus.proofs
