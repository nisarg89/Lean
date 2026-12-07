import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCategoryListIndex
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# One flat copied-market cursor to physical row and item

The category producer scans `A*(A*Q)` cells with one natural cursor.
Two fixed assignments recover its row and physical item by quotient
and remainder with respect to the public column count.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedFlatCursorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Decode the row and physical item from one flat array cursor. -/
def decodeCursor : Com :=
  .seq (.assign "copy.row"
      (.div (.var "copy.i") (.var "table.cols")))
    (.assign "copy.z"
      (.sub (.var "copy.i")
        (.mul (.var "copy.row")
          (.var "table.cols"))))

theorem decodeCursor_spec
    (B j M : ℕ) (hjB : j < B) (hMB : M < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.i" = j ∧
        σ.vars "table.cols" = M)
      decodeCursor
      (fun σ τ =>
        τ.vars "copy.row" = j / M ∧
        τ.vars "copy.z" = j % M ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      10 := by
  intro σ ⟨hj, hM⟩
  let row := j / M
  let prod := row * M
  have hrowB : row < B :=
    lt_of_le_of_lt (Nat.div_le_self j M) hjB
  have hprodLe : prod ≤ j := by
    dsimp [prod, row]
    exact Nat.div_mul_le_self j M
  have hprodB : prod < B := hprodLe.trans_lt hjB
  have hremB : j - prod < B := by omega
  have hrem : j - prod = j % M := by
    have h := Nat.mod_add_div j M
    dsimp [prod, row]
    rw [Nat.mul_comm (j / M) M]
    omega
  have hjEval : (Expr.var "copy.i").evalB B σ =
      some j := by
    simpa only [hj] using
      (evalB_var (B := B) (σ := σ) (x := "copy.i")
        (by simpa only [hj] using hjB))
  have hMEval : (Expr.var "table.cols").evalB B σ =
      some M := by
    simpa only [hM] using
      (evalB_var (B := B) (σ := σ) (x := "table.cols")
        (by simpa only [hM] using hMB))
  have hrowEval :
      (Expr.div (.var "copy.i")
        (.var "table.cols")).evalB B σ =
          some row := by
    simpa only [Bop.apply_div, row] using
      (evalB_bin (op := .div) hjEval hMEval hrowB)
  let υ := σ.setVar "copy.row" row
  have hrRow : Run B
      (.assign "copy.row"
        (.div (.var "copy.i")
          (.var "table.cols")))
      σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign hrowEval
  have hjEvalυ : (Expr.var "copy.i").evalB B υ =
      some j := by
    simpa [υ, hj] using
      (evalB_var (B := B) (σ := υ) (x := "copy.i")
        (by simpa [υ, hj] using hjB))
  have hrowEvalυ : (Expr.var "copy.row").evalB B υ =
      some row := by
    simpa [υ] using
      (evalB_var (B := B) (σ := υ) (x := "copy.row")
        (by simp [υ, hrowB]))
  have hMEvalυ : (Expr.var "table.cols").evalB B υ =
      some M := by
    simpa [υ, hM] using
      (evalB_var (B := B) (σ := υ)
        (x := "table.cols")
        (by simpa [υ, hM] using hMB))
  have hprodEval :
      (Expr.mul (.var "copy.row")
        (.var "table.cols")).evalB B υ =
          some prod := by
    simpa only [Bop.apply_mul, prod] using
      (evalB_bin (op := .mul) hrowEvalυ hMEvalυ hprodB)
  have hremEval :
      (Expr.sub (.var "copy.i")
        (.mul (.var "copy.row")
          (.var "table.cols"))).evalB B υ =
            some (j - prod) := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub) hjEvalυ hprodEval hremB)
  let τ := υ.setVar "copy.z" (j - prod)
  have hrItem : Run B
      (.assign "copy.z"
        (.sub (.var "copy.i")
          (.mul (.var "copy.row")
            (.var "table.cols"))))
      υ τ 6 := by
    simpa [τ, Expr.size] using Run.assign hremEval
  refine ⟨τ, ?_, ?_, ?_, rfl, rfl⟩
  · simpa [decodeCursor] using hrRow.seq hrItem
  · simp [τ, υ, row]
  · simp [τ, hrem]

end ExpandedFlatCursorRAM
end FairDivision.FE.Hardness
