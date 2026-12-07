import Lax808846Proofs.Spec

/-!
# Final output guard for the total HZ answer decoder

The record reader leaves `input.valid = 0` on an incomplete entry and
leaves a positive `input.remaining` value on trailing bits. This fixed
two-test guard writes the threshold answer only when both tests pass;
otherwise it writes the required empty default word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAnswerGuardRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Accept only a valid record with no unconsumed input words. -/
def guardedAnswerOutput (writer : Com) : Com :=
  .ite (.eq (.var "input.valid") (.lit 1))
    (.ite (.eq (.var "input.remaining") (.lit 0))
      writer .skip)
    .skip

/-- A malformed entry or trailing input produces no output bits. -/
theorem guardedAnswerOutput_reject_spec
    (B : ℕ) (writer : Com) (hB : 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "input.valid" = 0 ∨
        (σ.vars "input.valid" = 1 ∧
          0 < σ.vars "input.remaining" ∧
          σ.vars "input.remaining" < B))
      (guardedAnswerOutput writer)
      (fun σ τ => τ.out = σ.out)
      20 := by
  intro σ hbad
  rcases hbad with hbad | ⟨hvalid, hpositive, hremainingB⟩
  · have hcond :
        (Cond.eq (.var "input.valid") (.lit 1)).evalB B σ =
          some false := by
      simpa [hbad] using
        (evalB_condEq
          (evalB_var (B := B) (σ := σ)
            (x := "input.valid") (by
              rw [hbad]
              omega))
          (evalB_lit (B := B) (σ := σ) hB))
    refine ⟨σ, ?_, rfl⟩
    exact (Run.ite_false
      (c := .ite (.eq (.var "input.remaining") (.lit 0))
        writer .skip)
      hcond (Run.skip (B := B) (σ := σ))).mono
      (by simp [guardedAnswerOutput,
        Cond.size, Expr.size] <;> omega)
  · have houter :
        (Cond.eq (.var "input.valid") (.lit 1)).evalB B σ =
          some true := by
      simpa [hvalid] using
        (evalB_condEq
          (evalB_var (B := B) (σ := σ)
            (x := "input.valid") (by
              rw [hvalid]
              omega))
          (evalB_lit (B := B) (σ := σ) hB))
    have hinner :
        (Cond.eq (.var "input.remaining") (.lit 0)).evalB B σ =
          some false := by
      simpa [show σ.vars "input.remaining" ≠ 0 by omega]
        using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "input.remaining") hremainingB)
            (evalB_lit (B := B) (σ := σ)
              (by omega : 0 < B)))
    have hinside := Run.ite_false
      (c := writer) hinner
      (Run.skip (B := B) (σ := σ))
    refine ⟨σ, ?_, rfl⟩
    exact (Run.ite_true
      (d := (.skip : Com)) houter hinside).mono
      (by simp [guardedAnswerOutput,
        Cond.size, Expr.size] <;> omega)

/-- If both validity tests pass, the guard runs its writer and transfers
the writer's complete postcondition with only constant overhead. -/
theorem guardedAnswerOutput_accept_spec
    (B K : ℕ) (writer : Com)
    (P : Env → Prop) (Q : Env → Env → Prop)
    (hB : 1 < B)
    (hwriter : Spec B P writer Q K) :
    Spec B
      (fun σ => P σ ∧
        σ.vars "input.valid" = 1 ∧
        σ.vars "input.remaining" = 0)
      (guardedAnswerOutput writer)
      Q (K + 10) := by
  intro σ ⟨hpre, hvalid, hremaining⟩
  obtain ⟨τ, hrun, hpost⟩ := hwriter σ hpre
  have houter :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B σ =
        some true := by
    simpa [hvalid] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "input.valid") (by
            rw [hvalid]
            omega))
        (evalB_lit (B := B) (σ := σ) hB))
  have hinner :
      (Cond.eq (.var "input.remaining") (.lit 0)).evalB B σ =
        some true := by
    simpa [hremaining] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "input.remaining") (by
            rw [hremaining]
            omega))
        (evalB_lit (B := B) (σ := σ)
          (by omega : 0 < B)))
  have hinside := Run.ite_true
    (d := (.skip : Com)) hinner hrun
  refine ⟨τ, ?_, hpost⟩
  exact (Run.ite_true
    (d := (.skip : Com)) houter hinside).mono
    (by simp [guardedAnswerOutput,
      Cond.size, Expr.size] <;> omega)

end HZAnswerGuardRAM
end FairDivision.FE.Hardness
