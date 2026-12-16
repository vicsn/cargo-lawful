import CommonwareVerification.Check
import CommonwareVerification.CheckTest
import CommonwareVerification.Prelude
import CommonwareVerification.Result
import CommonwareVerification.Roster
import CommonwareVerification.Slice

/-! # The checker that `cargo lawful` builds every proof with

- `Check`: `#check_lawful` and `lawful%`, `#check_claims` and `claim%`. Trusted.
- `CheckTest`: tests of `#check_claims`.
- `Prelude`: names the result monad of the pinned Aeneas build. Trusted; every extraction
  includes it.
- `Result`: lemmas about programs that return. Checked.
- `Roster`: `#lawful_roster`, which lists the implementations to prove. It checks nothing.
- `Slice`: specs of slice `==` on bytes and on `u64`. Checked.
-/
