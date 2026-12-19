import LawfulCheck.Auto
import Kernel.Gen.Funs

/-! A lemma of the kernel's proof library about `kernel::bump`, which the protocol's proofs reuse. -/

open Aeneas Aeneas.Std Result

namespace kernel

/-- Bumping a counter within the limit gives a counter within the limit. -/
@[step]
theorem bump_within_limit (c : Counter) (h : c.value.val ≤ 100) :
    bump c ⦃ d => d.value.val ≤ 100 ⦄ := by
  unfold bump
  simp only [LIMIT]
  split
  · step*
  · simpa using h

end kernel
