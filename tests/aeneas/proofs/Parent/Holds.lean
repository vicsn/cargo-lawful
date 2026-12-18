import LawfulCheck.Auto
import LawfulCheck.Check
import Parent.Gen.Funs

/-! The claim of `parent::formal::claims`: flipping a flag twice gives back the flag. -/

namespace parent.formal.claims

theorem flip_twice.holds : claim% flip_twice := by
  lawful_auto

end parent.formal.claims
