module
prelude
public import Expected
import Anneal.MirWp

/-! The law `involutive` of `LawfulToggle` for `bool`: `<bool as LawfulToggle>::involutive` returns
`true` on both booleans. Each body runs to completion on each of its valid arguments. -/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem beq_bool {t : MirTy} (h : t.beq .bool = true) : t = .bool := by
  cases t <;> first | rfl | (simp [MirTy.beq] at h) | (unfold MirTy.beq at h; simp at h)

private theorem ty_bool {v : Val} (h : v.ty? = some .bool) : ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | _ => unfold Val.ty? at h; (repeat' split at h) <;> simp_all

private theorem checkVal_bool {v : Val} (h : checkVal v .bool = true) : ∃ b, v = .bool b := by
  unfold checkVal at h
  cases hv : v.ty? with
  | none => rw [hv] at h; cases h
  | some t =>
    rw [hv] at h
    rw [beq_bool h] at hv
    exact ty_bool hv

/-- The valid arguments of a function of one `bool`. -/
private theorem args_bool {args : List Val} (h : checkArgsMatch args [.bool] = true) :
    ∃ b, args = [.bool b] := by
  match args, h with
  | [v], h =>
    have hv : checkVal v .bool = true := by simpa [checkArgsMatch] using h
    have ⟨b, hb⟩ := checkVal_bool hv
    subst hb
    exact ⟨b, rfl⟩
  | [], h => simp [checkArgsMatch] at h
  | _ :: _ :: _, h => simp [checkArgsMatch] at h

/-- The valid arguments of a function of two `bool`s. -/
private theorem args_bool2 {args : List Val} (h : checkArgsMatch args [.bool, .bool] = true) :
    ∃ a b, args = [.bool a, .bool b] := by
  match args, h with
  | [v, w], h =>
    simp [checkArgsMatch] at h
    have ⟨a, ha⟩ := checkVal_bool h.1
    subst ha
    have ⟨b, hb⟩ := checkVal_bool h.2
    subst hb
    exact ⟨a, b, rfl⟩
  | [], h => simp [checkArgsMatch] at h
  | [_], h => simp [checkArgsMatch] at h
  | _ :: _ :: _ :: _, h => simp [checkArgsMatch] at h

/-- A run that ends in `out` is well formed, terminates, and ends only in `out`. -/
private theorem of_exec {p : Program} {q : Query} {fuel : Nat} {out : TerminalOut}
    (h : execProg p fuel q (fun o => o = out)) :
    WellFormed p q ∧ ¬ Diverges p q ∧ ∀ o, Behavior p q o → o = out := by
  have ⟨⟨wf, post⟩, terminates, _⟩ :=
    wellFormed_and_spec_of_wp p q fuel (fun o => o = out) (wpProg_of_execProg h)
  exact ⟨wf, terminates, post⟩

private def ret (b : Bool) : TerminalOut := .returned ⟨.bool b, ⟨[]⟩⟩

theorem involutive (b : Bool) :
    execProg Captured.program 100 { args := [.bool b] } (fun o => o = ret true) := by
  cases b <;> rfl

theorem toggle (b : Bool) :
    execProg (entryProgForBody Captured.program 1) 100 { args := [.bool b] }
      (fun o => o = ret (!b)) := by
  cases b <;> rfl

theorem same (a b : Bool) :
    execProg (entryProgForBody Captured.program 2) 100 { args := [.bool a, .bool b] }
      (fun o => o = ret (a == b)) := by
  cases a <;> cases b <;> rfl

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    match id, found with
    | 0, found =>
      have same : Captured.body_0 = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun args valid _ => ?_⟩
      have ⟨b, hb⟩ := args_bool valid
      subst hb
      exact (of_exec (involutive b)).1
    | 1, found =>
      have same : Captured.body_1 = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun args valid _ => ?_⟩
      have ⟨b, hb⟩ := args_bool valid
      subst hb
      exact (of_exec (toggle b)).1
    | 2, found =>
      have same : Captured.body_2 = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, fun args valid _ => ?_⟩
      have ⟨a, b, hargs⟩ := args_bool2 valid
      subst hargs
      exact (of_exec (same a b)).1
    | _ + 3, found => cases found
  · refine ⟨Captured.body_0, rfl, fun args valid => ?_⟩
    have ⟨b, hb⟩ := args_bool valid
    subst hb
    have ⟨wf, terminates, post⟩ := of_exec (involutive b)
    exact ⟨⟨wf, fun o behavior => ⟨_, post o behavior⟩⟩, terminates⟩

end Proof
