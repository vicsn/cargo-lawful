import LawfulCheck.Auto
import LawfulCheck.Check
import Protocol.Gen.Funs
import Kernel.Bump

/-! The claims of `protocol::formal::claims`. The protocol's extraction names the kernel's Lean
definitions (`kernel.bump`), so the lemma of the kernel's proof library applies to it. -/

open Aeneas Aeneas.Std Result

namespace protocol.formal.claims

theorem advance_within.holds : claim% advance_within := by
  intro c
  unfold advance_within advance
  simp only [kernel.LIMIT]
  split
  · rfl
  · apply LawfulCheck.ok_true
    step with kernel.bump_within_limit as ⟨d, hd⟩
    step with kernel.bump_within_limit as ⟨e, he⟩
    simp only [decide_eq_true_eq]
    scalar_tac

theorem open_below.holds : claim% open_below := by
  lawful_auto

/-- The kernel's generic `twice` and the default method `first` of its trait, applied to the
protocol's implementation of the trait. -/
theorem halt_halts.holds : claim% halt_halts := by
  lawful_auto

end protocol.formal.claims
