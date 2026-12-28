import LawfulCheck.Audit
import LawfulCheck.Result

/-! # Tests of `#law_audit`

Checks that `#law_audit` reports:
- only the `Externals` fields a law actually uses (not unused fields),
- reachable `opaque` types and `opaque` functions,
- `Assumed*` trait laws in a law's signature.
-/

open Aeneas Aeneas.Std Result

namespace AuditTest

/-- [audit_test::OpaqueType]:
Source: 'src/lib.rs', lines 1:0-1:10 -/
noncomputable opaque OpaqueType : Type

/-- [audit_test::opaque_helper]:
Source: 'src/lib.rs', lines 2:0-2:10 -/
noncomputable opaque opaque_helper : Nat → Result Nat

structure Externals where
  /-- [dep::used_ext] -/
  used_ext : Nat → Result Nat
  /-- [dep::unused_ext] -/
  unused_ext : Nat → Result Nat

structure AssumedFoo (α : Type) where
  check : α → Result Bool

/-- [audit_test::lawful::AssumedFoo::check]:
Source: 'src/lawful/environment/model.rs', lines 10:0-12:1 -/
def AssumedFoo.check.default {α : Type} (_ : AssumedFoo α) (_ : α) : Result Bool :=
  ok true

namespace lawful.laws

/-- [audit_test::lawful::laws::uses_ext_and_opaque]:
Source: 'src/lawful/laws.rs', lines 20:0-25:1 -/
noncomputable def uses_ext_and_opaque (ext : Externals) (_ : OpaqueType) (n : Nat) : Result Bool := do
  let _ ← ext.used_ext n
  let _ ← opaque_helper n
  ok true

/-- [audit_test::lawful::laws::uses_assumed]:
Source: 'src/lawful/laws.rs', lines 30:0-33:1 -/
def uses_assumed {α : Type} (F : AssumedFoo α) (x : α) : Result Bool :=
  AssumedFoo.check.default F x

end lawful.laws

/--
info: assumed_trait	uses_assumed	AuditTest.AssumedFoo	check	audit_test::lawful::AssumedFoo::check	src/lawful/environment/model.rs	10	12
fn	uses_assumed	AuditTest.lawful.laws.uses_assumed	audit_test::lawful::laws::uses_assumed	src/lawful/laws.rs	30	33	AuditTest.AssumedFoo.check.default
fn	uses_assumed	AuditTest.AssumedFoo.check.default	audit_test::lawful::AssumedFoo::check	src/lawful/environment/model.rs	10	12	
fn	uses_ext_and_opaque	AuditTest.lawful.laws.uses_ext_and_opaque	audit_test::lawful::laws::uses_ext_and_opaque	src/lawful/laws.rs	20	25	
external	uses_ext_and_opaque	AuditTest.Externals	used_ext	dep::used_ext
opaque_type	uses_ext_and_opaque	AuditTest.OpaqueType	audit_test::OpaqueType	src/lib.rs	1	1
opaque_fn	uses_ext_and_opaque	AuditTest.opaque_helper	audit_test::opaque_helper	src/lib.rs	2	2
-/
#guard_msgs in
run_cmd do
  let (_, lines) ← LawAudit.auditLawModule `AuditTest.lawful.laws
  Lean.logInfo (String.intercalate "\n" lines.toList)

end AuditTest
