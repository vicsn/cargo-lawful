import LawfulCheck.Auto
import LawfulCheck.Contract
import Child.Gen.Funs

-- Written by cargo lawful: prove each contract, replacing skip. A proved contract
-- is a step spec of the function it calls first, for the contracts after it and the trait laws.

set_option maxHeartbeats 1000000 in
theorem child.contract_count_on.holds : law% child.contract_count_on := by
  lawful_auto

@[step] theorem child.contract_count_on.spec : contract_spec% child.contract_count_on := by
  contract_spec_of child.contract_count_on.holds

set_option maxHeartbeats 1000000 in
theorem child.contract_toggle.holds : law% child.contract_toggle := by
  lawful_auto

@[step] theorem child.contract_toggle.spec : contract_spec% child.contract_toggle := by
  contract_spec_of child.contract_toggle.holds
