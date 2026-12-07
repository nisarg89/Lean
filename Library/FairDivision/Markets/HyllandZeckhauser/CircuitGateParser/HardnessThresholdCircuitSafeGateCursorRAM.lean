import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTableProgram
import Mathlib.Tactic

/-!
# Physical accepted/rejected gate-cursor transition

The fixed branch increments the cursor after a valid record and jumps
it to the declared count after an invalid record. Both outcomes have a
constant physical instruction allowance. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateCursorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateTableProgram

/-- Accepted record: advance by one, preserving the validity flag and
all input and array data. -/
theorem advanceOrStopGateCursor_valid
    (B k : ℕ) (σ : Env)
    (hB : 1 < B)
    (hkB : k + 1 < B)
    (hg : σ.vars "gate.g" = k)
    (hvalid : σ.vars "input.valid" = 1) :
    ∃ τ, Run B advanceOrStopGateCursor
        σ τ 44 ∧
      τ.vars "gate.g" = k + 1 ∧
      τ.vars "input.valid" = 1 ∧
      τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hcond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B σ =
          some true := by
    simpa [hvalid] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "input.valid")
          (by simpa only [hvalid]
            using hB))
        (evalB_lit hB))
  have hcursorEval :
      (Expr.var "gate.g").evalB B σ =
        some k := by
    rw [← hg]
    apply evalB_var
    rw [hg]
    omega
  have hnextEval :
      (Expr.add (.var "gate.g")
        (.lit 1)).evalB B σ =
          some (k + 1) := by
    exact evalB_bin (op := .add) hcursorEval (evalB_lit hB) hkB
  let τ := σ.setVar "gate.g" (k + 1)
  have hrAssign : Run B
      (.assign "gate.g"
        (.add (.var "gate.g")
          (.lit 1)))
      σ τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign hnextEval)
  have hr : Run B advanceOrStopGateCursor
      σ τ 44 := by
    simpa [advanceOrStopGateCursor] using
      (Run.ite_true
        (d := (.assign "gate.g"
          (.var "gate.count")))
        hcond hrAssign).mono
          (by simp [Cond.size, Expr.size])
  exact ⟨τ, hr,
    by simp [τ, Env.setVar],
    by simpa [τ, Env.setVar]
      using hvalid,
    by simp [τ, Env.setVar],
    by simp [τ, Env.setVar]⟩

/-- Rejected record: jump to the declared gate count without changing
the input tape, output tape, or edge-index array. -/
theorem advanceOrStopGateCursor_invalid
    (B m : ℕ) (σ : Env)
    (hB : 1 < B)
    (hmB : m < B)
    (hcount : σ.vars "gate.count" = m)
    (hvalid : σ.vars "input.valid" = 0) :
    ∃ τ, Run B advanceOrStopGateCursor
        σ τ 44 ∧
      τ.vars "gate.g" = m ∧
      τ.vars "input.valid" = 0 ∧
      τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hcond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B σ =
          some false := by
    simpa [hvalid] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "input.valid")
          (by simpa only [hvalid]
            using (show 0 < B by omega)))
        (evalB_lit hB))
  have hcountEval :
      (Expr.var "gate.count").evalB B σ =
        some m := by
    rw [← hcount]
    apply evalB_var
    rwa [hcount]
  let τ := σ.setVar "gate.g" m
  have hrAssign : Run B
      (.assign "gate.g"
        (.var "gate.count"))
      σ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign hcountEval)
  have hr : Run B advanceOrStopGateCursor
      σ τ 44 := by
    simpa [advanceOrStopGateCursor] using
      (Run.ite_false
        (c := (.assign "gate.g"
          (.add (.var "gate.g")
            (.lit 1))))
        hcond hrAssign).mono
          (by simp [Cond.size, Expr.size])
  exact ⟨τ, hr,
    by simp [τ, Env.setVar],
    by simpa [τ, Env.setVar]
      using hvalid,
    by simp [τ, Env.setVar],
    by simp [τ, Env.setVar]⟩

end CircuitSafeGateCursorRAM
end FairDivision.FE.Hardness
