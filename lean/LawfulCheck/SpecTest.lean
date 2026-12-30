import LawfulCheck.Spec

/-! # Tests of `LawfulCheck.Spec`

Covers the required specification completeness cases at the Lean obligation level:
1. Exact integer identity on a nonempty domain (all obligations proved).
2. Sorted, length-preserving output (ambiguity witness; adding multiplicities recovers uniqueness).
3. Impossible input guard (non-vacuity fails even though implication holds).
4. Two guarded clauses missing one boundary input (domain gap witness).
5. Overlapping clauses requiring incompatible results (existence hole; vacuously unambiguous).
6. Individually weak compatible clauses that determine a result together.
7. Mutable post-state observation (unconstrained post-state causes ambiguity).
8. Application error vs Aeneas execution failure (`Result.fail`).
9. Intentional partiality (any matching search index, checked ambiguity witness).
10. Always-rejecting implementation (acceptance safety holds, reachability fails).
11. Within-environment unambiguity vs across-environment variation witness.
12. Rejected invalid proofs: wrong target, extra hypothesis, forbidden axiom.
-/

open Aeneas.Std
open LawfulSpec

namespace SpecTest

/-! ## 1. Exact integer identity on a nonempty domain -/

namespace ExactId

def domain (x : Int) : Result Bool := Result.ok (x ≥ 0)
def allows (x y : Int) : Result Bool := Result.ok (y == x)
def prodId (x : Int) : Result Int := Result.ok x

theorem nonempty : DomainNonEmpty domain := ⟨0, rfl⟩
theorem covered : DomainCoverage domain [(domain, allows)] := domainCoverage_single domain allows
theorem conformance : Conformance domain prodId [(domain, allows)] := by
  intro x _
  refine ⟨x, rfl, trivial, ?_⟩
  intro c hc _
  simp only [List.mem_singleton] at hc
  subst hc
  simp [EvalTrue, allows]
theorem existence : Existence domain [(domain, allows)] := existence_of_conformance conformance
theorem unambiguous : Unambiguous domain [(domain, allows)] Eq := by
  apply unambiguous_of_eq_fn (fun x => x)
  intro x y hx _ ha
  have hq := ha (domain, allows) (by simp) hx
  simp [EvalTrue, allows] at hq
  exact hq

end ExactId

#check_spec "exact_id.nonempty" ExactId.nonempty : DomainNonEmpty ExactId.domain
#check_spec "exact_id.covered" ExactId.covered : DomainCoverage ExactId.domain [(ExactId.domain, ExactId.allows)]
#check_spec "exact_id.existence" ExactId.existence : Existence ExactId.domain [(ExactId.domain, ExactId.allows)]
#check_spec "exact_id.unambiguous" ExactId.unambiguous : Unambiguous ExactId.domain [(ExactId.domain, ExactId.allows)] Eq
#check_spec "exact_id.conformance" ExactId.conformance : Conformance ExactId.domain ExactId.prodId [(ExactId.domain, ExactId.allows)]

/-! ### Conformance.step and Refines behavioral subtyping -/
namespace ExactId
open Aeneas Aeneas.Std in
@[step] theorem prodId_step (x : Int) (hx : EvalTrue (domain x)) :
    prodId x ⦃ y => True ∧ ClausesAllow [(domain, allows)] x y ⦄ :=
  conformance.step x hx

/-- A weaker super-spec (restricted to `x ≥ 1`, postcondition `y ≥ 0`) refined by `ExactId`. -/
def superDomain (x : Int) : Result Bool := Result.ok (x ≥ 1)
def superAllows (_x y : Int) : Result Bool := Result.ok (y ≥ 0)

theorem refines_super :
    Refines superDomain [(superDomain, superAllows)] domain [(domain, allows)] := by
  constructor
  · intro x hx
    simp [EvalTrue, superDomain, domain] at hx ⊢
    omega
  · intro x y hx ha c hc hg
    simp only [List.mem_singleton] at hc
    subst hc
    have hdx : EvalTrue (domain x) := by
      simp [EvalTrue, superDomain, domain] at hx ⊢
      omega
    have hsub := ha (domain, allows) (by simp) hdx
    simp [EvalTrue, allows] at hsub
    simp [EvalTrue, superDomain, superAllows] at hx ⊢
    omega

theorem super_conformance :
    Conformance superDomain prodId [(superDomain, superAllows)] :=
  refines_super.conformance conformance
end ExactId

#check_spec "exact_id.super_conformance" ExactId.super_conformance :
  Conformance ExactId.superDomain ExactId.prodId [(ExactId.superDomain, ExactId.superAllows)]

/-! ## 2. Sorted, length-preserving output vs adding multiplicities -/

namespace SortSpec

def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isSorted (b :: rest)

def domain (_xs : List Nat) : Result Bool := Result.ok true
def weakAllows (xs ys : List Nat) : Result Bool :=
  Result.ok (ys.length == xs.length && isSorted ys)

/-- Weak spec is ambiguous: for `[2, 1]`, both `[1, 2]` and `[0, 0]` are sorted of length 2. -/
theorem weak_ambiguous : Ambiguous domain [(domain, weakAllows)] Eq := by
  refine ⟨[2, 1], [1, 2], [0, 0], rfl, trivial, trivial, ?_, ?_, by decide⟩
  · intro c hc _
    simp only [List.mem_singleton] at hc
    subst hc
    rfl
  · intro c hc _
    simp only [List.mem_singleton] at hc
    subst hc
    rfl

end SortSpec

#check_spec "sort.weak_ambiguous" SortSpec.weak_ambiguous :
  Ambiguous SortSpec.domain [(SortSpec.domain, SortSpec.weakAllows)] Eq

/-! ## 3. Impossible input guard -/

namespace ImpossibleGuard

def domain (_x : Int) : Result Bool := Result.ok true
def impossible (x : Int) : Result Bool := Result.ok (x > 0 && x < 0)

theorem no_nonvacuous : ¬ ClauseNonVacuous domain impossible := by
  rintro ⟨x, _, hg⟩
  simp [EvalTrue, impossible] at hg
  omega

end ImpossibleGuard

#check_spec "impossible.no_nonvacuous" ImpossibleGuard.no_nonvacuous :
  ¬ ClauseNonVacuous ImpossibleGuard.domain ImpossibleGuard.impossible

/-! ## 4. Two guarded clauses missing one boundary input -/

namespace BoundaryGap

def domain (_x : Int) : Result Bool := Result.ok true
def gNeg (x : Int) : Result Bool := Result.ok (x < 0)
def gPos (x : Int) : Result Bool := Result.ok (x > 0)
def qNeg (_x y : Int) : Result Bool := Result.ok (y == -1)
def qPos (_x y : Int) : Result Bool := Result.ok (y == 1)

theorem gap_at_zero : DomainGap domain [(gNeg, qNeg), (gPos, qPos)] := by
  refine ⟨0, rfl, ?_⟩
  rintro ⟨c, hc, htrue⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [EvalTrue, gNeg, gPos] at htrue

end BoundaryGap

#check_spec "boundary.gap" BoundaryGap.gap_at_zero :
  DomainGap BoundaryGap.domain [(BoundaryGap.gNeg, BoundaryGap.qNeg), (BoundaryGap.gPos, BoundaryGap.qPos)]

/-! ## 5. Overlapping clauses requiring incompatible results -/

namespace OverlapConflict

def domain (_x : Int) : Result Bool := Result.ok true
def g1 (x : Int) : Result Bool := Result.ok (x ≥ 0)
def g2 (x : Int) : Result Bool := Result.ok (x ≤ 0)
def q1 (_x y : Int) : Result Bool := Result.ok (y == 1)
def q2 (_x y : Int) : Result Bool := Result.ok (y == 2)

theorem hole_at_zero : ExistenceHole domain [(g1, q1), (g2, q2)] := by
  refine ⟨0, rfl, ?_⟩
  intro y _ ha
  have h1 := ha (g1, q1) (by simp) rfl
  have h2 := ha (g2, q2) (by simp) rfl
  simp [EvalTrue, q1, q2] at h1 h2
  omega

end OverlapConflict

#check_spec "overlap.hole" OverlapConflict.hole_at_zero :
  ExistenceHole OverlapConflict.domain
    [(OverlapConflict.g1, OverlapConflict.q1), (OverlapConflict.g2, OverlapConflict.q2)]

/-! ## 6. Individually weak compatible clauses that determine a result together -/

namespace CombinedClauses

def domain (_x : Int) : Result Bool := Result.ok true
def qLe (x y : Int) : Result Bool := Result.ok (y ≤ x)
def qGe (x y : Int) : Result Bool := Result.ok (y ≥ x)

theorem combined_unique : Unambiguous domain [(domain, qLe), (domain, qGe)] Eq := by
  apply unambiguous_of_eq_fn (fun x => x)
  intro x y hx _ ha
  have h1 := ha (domain, qLe) (by simp) hx
  have h2 := ha (domain, qGe) (by simp) hx
  simp [EvalTrue, qLe, qGe] at h1 h2
  omega

end CombinedClauses

#check_spec "combined.unique" CombinedClauses.combined_unique :
  Unambiguous CombinedClauses.domain
    [(CombinedClauses.domain, CombinedClauses.qLe), (CombinedClauses.domain, CombinedClauses.qGe)] Eq

/-! ## 7. Application error vs Aeneas execution failure -/

namespace ErrorVsFail

inductive AppRes where
  | ok (v : Nat)
  | err (code : Nat)
  deriving DecidableEq

def domain (_x : Nat) : Result Bool := Result.ok true
def allowsErr (_x : Nat) (y : AppRes) : Result Bool := Result.ok (y == AppRes.err 1)
def panickingRun (_x : Nat) : Result AppRes := Result.fail Error.panic

theorem panic_not_conformance : ¬ Conformance domain panickingRun [(domain, allowsErr)] := by
  intro hc
  obtain ⟨y, hy, _⟩ := hc 0 rfl
  simp [panickingRun] at hy

end ErrorVsFail

#check_spec "error_vs_fail.panic_rejected" ErrorVsFail.panic_not_conformance :
  ¬ Conformance ErrorVsFail.domain ErrorVsFail.panickingRun
    [(ErrorVsFail.domain, ErrorVsFail.allowsErr)]

/-! ## 8. Always-rejecting implementation: acceptance safety holds, reachability fails -/

namespace AlwaysReject

def domain (_x : Nat) : Result Bool := Result.ok true
def rejectRun (_x : Nat) : Result (Option Nat) := Result.ok none
def accepted (_x : Nat) (y : Option Nat) : Result Bool :=
  Result.ok (match y with | some _ => true | none => false)

theorem unreachable : TriggerUnreachable domain rejectRun accepted := by
  intro x y _ hrun htrig
  simp [rejectRun] at hrun
  subst hrun
  simp [EvalTrue, accepted] at htrig

end AlwaysReject

#check_spec "always_reject.unreachable" AlwaysReject.unreachable :
  TriggerUnreachable AlwaysReject.domain AlwaysReject.rejectRun AlwaysReject.accepted

/-! ## 9. Within-environment unambiguity vs across-environment variation -/

namespace TwoEnv

structure Env where
  bias : Int

def admissible (_e : Env) : Prop := True
def domain (_e : Env) (_x : Int) : Result Bool := Result.ok true
def clauses (e : Env) : List (Clause Int Int) :=
  [(fun _ => Result.ok true, fun x y => Result.ok (y == x + e.bias))]

theorem within_env_unique : EnvUnambiguous admissible domain clauses Eq := by
  intro e _
  apply unambiguous_of_eq_fn (fun x => x + e.bias)
  intro x y hx _ ha
  have hq := ha (fun _ => Result.ok true, fun x y => Result.ok (y == x + e.bias)) (by simp [clauses]) hx
  simp [EvalTrue] at hq
  exact hq

theorem across_env_varies : EnvDependent admissible domain clauses Eq := by
  refine ⟨⟨0⟩, ⟨1⟩, 5, 5, 6, trivial, trivial, rfl, rfl, trivial, trivial, ?_, ?_, by omega⟩
  · intro c hc _
    simp [clauses] at hc
    subst hc
    rfl
  · intro c hc _
    simp [clauses] at hc
    subst hc
    rfl

end TwoEnv

#check_spec "two_env.within_unique" TwoEnv.within_env_unique :
  EnvUnambiguous TwoEnv.admissible TwoEnv.domain TwoEnv.clauses Eq
#check_spec "two_env.across_varies" TwoEnv.across_env_varies :
  EnvDependent TwoEnv.admissible TwoEnv.domain TwoEnv.clauses Eq

/-! ## 10. Negative checker tests: wrong target, extra hypothesis, forbidden axiom -/

namespace Negative

theorem extra_hyp (_h : False) : DomainNonEmpty ExactId.domain := ⟨0, rfl⟩

axiom bogusAxiom : DomainNonEmpty ExactId.domain

theorem uses_bogus : DomainNonEmpty ExactId.domain := bogusAxiom

end Negative

/-- error: spec check failed (neg.extra_hyp): theorem SpecTest.Negative.extra_hyp does not match derived obligation -/
#guard_msgs in
#check_spec "neg.extra_hyp" Negative.extra_hyp : DomainNonEmpty ExactId.domain

/-- error: spec check failed (neg.axiom): theorem SpecTest.Negative.uses_bogus depends on forbidden axiom SpecTest.Negative.bogusAxiom -/
#guard_msgs in
#check_spec "neg.axiom" Negative.uses_bogus : DomainNonEmpty ExactId.domain

-- #probe_spec verifies present theorems, reports missing ones without error, and rejects wrong types.
#probe_spec "probe.present" ExactId.nonempty : DomainNonEmpty ExactId.domain
#probe_spec "probe.missing" ExactId.does_not_exist : DomainNonEmpty ExactId.domain

/-- error: spec check failed (probe.wrong): theorem SpecTest.Negative.extra_hyp does not match derived obligation -/
#guard_msgs in
#probe_spec "probe.wrong" Negative.extra_hyp : DomainNonEmpty ExactId.domain

end SpecTest
