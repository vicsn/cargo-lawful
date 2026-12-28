import LawfulCheck.Auto
import LawfulCheck.Check
import Parent.Gen.Funs

/-! The law of `parent::lawful::laws`: flipping a flag twice gives back the flag. -/

namespace parent.lawful.laws

theorem flip_twice.holds : law% flip_twice := by
  lawful_auto

end parent.lawful.laws
