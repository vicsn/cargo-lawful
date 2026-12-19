import LawfulCheck.Auto
import LawfulCheck.Check
import App.Gen.Funs
import Kernel.Bump

/-! The claims of `app::formal::claims`. The app's extraction names the Lean definitions of the
kernel's extraction, whose proof library comes from the kernel's repository. -/

open Aeneas Aeneas.Std Result

namespace app.formal.claims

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

theorem stop_stops.holds : claim% stop_stops := by
  lawful_auto

end app.formal.claims
