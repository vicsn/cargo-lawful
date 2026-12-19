import LawfulCheck.Auto
import LawfulCheck.Check
import Kernel.Bump

/-! The claims of `kernel::formal::claims`. -/

open Aeneas Aeneas.Std Result

namespace kernel.formal.claims

theorem bump_within.holds : claim% bump_within := by
  intro c
  unfold bump_within
  simp only [LIMIT]
  split
  · rfl
  · apply LawfulCheck.ok_true
    step with bump_within_limit as ⟨d, hd⟩
    simp only [decide_eq_true_eq]
    scalar_tac

theorem side_at_limit.holds : claim% side_at_limit := by
  lawful_auto

theorem idle_stays.holds : claim% idle_stays := by
  lawful_auto

end kernel.formal.claims
