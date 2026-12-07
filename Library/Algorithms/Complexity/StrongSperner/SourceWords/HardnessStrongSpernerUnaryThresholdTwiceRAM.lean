import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdOperandsRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed doubled-threshold scalar for a table cell

The nested threshold-table loop increments the threshold cursor. One
fixed multiplication gives the offset shared by its AND and OR
operand leaves.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdTwiceRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def prepareTwiceThreshold : Com :=
  .assign "unary.twiceThreshold"
    (.mul (.lit 2) (.var "unary.threshold"))

theorem prepareTwiceThreshold_spec
    (B r : ℕ)
    (hB : 2 < B)
    (hr : r < B) (htwice : 2 * r < B) :
    Spec B
      (fun σ => σ.vars "unary.threshold" = r)
      prepareTwiceThreshold
      (fun σ τ =>
        τ.vars "unary.twiceThreshold" = 2 * r ∧
        τ.vars "unary.threshold" = r ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      4 := by
  intro σ hrσ
  have e2 : (Expr.lit 2).evalB B σ =
      some 2 := evalB_lit (by omega)
  have er : (Expr.var "unary.threshold").evalB B σ =
      some r := by
    simpa [hrσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.threshold")
        (by simpa [hrσ] using hr))
  have edouble :
      (Expr.mul (.lit 2)
        (.var "unary.threshold")).evalB B σ =
          some (2 * r) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) e2 er
        (by simpa only [hrσ, Bop.apply_mul]
          using htwice))
  let τ := σ.setVar "unary.twiceThreshold"
    (2 * r)
  have hrun : Run B prepareTwiceThreshold
      σ τ 4 := by
    simpa [prepareTwiceThreshold,
      τ, Expr.size] using Run.assign edouble
  exact ⟨τ, hrun,
    by simp [τ],
    by simp [τ, hrσ],
    by simp [τ],
    by simp [τ],
    by simp [τ]⟩

end StrongSpernerUnaryThresholdTwiceRAM
end FairDivision.FE.Hardness
