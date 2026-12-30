import LawfulCheck.Audit
import LawfulCheck.AuditTest
import LawfulCheck.Auto
import LawfulCheck.AutoTest
import LawfulCheck.Check
import LawfulCheck.CheckTest
import LawfulCheck.Contract
import LawfulCheck.ContractTest
import LawfulCheck.Trace
import LawfulCheck.Prelude
import LawfulCheck.Result
import LawfulCheck.Roster
import LawfulCheck.Slice
import LawfulCheck.Spec
import LawfulCheck.SpecTest

/-! # The checker that `cargo lawful` builds every proof with

- `Auto`: `lawful_auto`, which tries to close a goal about extracted code without help.
  Checked.
- `AutoTest`: tests of `lawful_auto`.
- `Check`: `#check_lawful` and `lawful%`, `#check_laws` and `law%`. Trusted.
- `CheckTest`: tests of `#check_laws`.
- `Contract`: contracts, `#check_contracts` and `contract_spec%`. Checked.
- `ContractTest`: tests of contracts.
- `Prelude`: names the result monad of the pinned Aeneas build. Trusted; every extraction
  includes it.
- `Result`: lemmas about programs that return. Checked.
- `Trace`: what `Audit` follows the bodies of the extracted definitions with. It checks nothing.
- `Roster`: `#lawful_roster`, which lists the implementations to prove. It checks nothing.
- `Slice`: specs of slice `==` on bytes and on `u64`. Checked.
-/
