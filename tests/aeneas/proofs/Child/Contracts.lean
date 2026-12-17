import LawfulCheck.Auto
import LawfulCheck.Contract
import Child.Gen.Funs

-- Written by cargo lawful: prove each contract, replacing skip. A proved contract
-- is a step spec of the function it calls first, for the contracts after it and the laws.

theorem child.contract_toggle.holds : claim% child.contract_toggle := by
  lawful_auto

@[step] theorem child.contract_toggle.spec : contract_spec% child.contract_toggle := by
  contract_spec_of child.contract_toggle.holds
