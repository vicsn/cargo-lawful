import LawfulCheck.Auto
import LawfulCheck.Check
import Child.Gen.Funs

/-! The law of `parent::LawfulToggle` for `child::Switch`: toggling twice gives back the switch. -/

open Aeneas Aeneas.Std Result

namespace child.Switch.Insts.ParentLawfulToggle

theorem involutive.holds : lawful% child.Switch.Insts.ParentLawfulToggle involutive := by
  intro x
  cases x with
  | mk on =>
    cases on <;>
      simp [parent.LawfulToggle.involutive.default, child.Switch.Insts.ParentLawfulToggle,
        toggle, same]

end child.Switch.Insts.ParentLawfulToggle

/-! The claim of `child::formal::claims`: toggling changes a switch. -/

namespace child.formal.claims

theorem toggle_flips.holds : claim% toggle_flips := by
  lawful_auto

end child.formal.claims
