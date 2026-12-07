import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetHeight
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetScalarsRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryScalarArrayRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Compute and store the actual correction-LP distance budget

The completed first-LP matrix determines its row surpluses.  The fixed
program computes their total, multiplies by the exact integer `2n`,
and initializes and fills the one-cell rational array consumed by the
correction-LP bank assembler.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryCorrectionBudgetRAM

open RecoveryBudgetMatrixForm RecoveryBudgetHeight
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE.RAMArrayLengthPreservation

/-- One height for the computed surplus total and the literal factor. -/
def operandHeight (n H : ℕ) : ℕ := max (surplusHeight n H) (2 * n + 1)

structure WordBounds (n H B : ℕ) : Prop where
  surplus : RecoverySurplusTotalRAM.WordBounds n H B
  factor : 2 * (operandHeight n H) ^ 2 + 3 < B

/-- The distance budget is calculated before its array is consumed. -/
def correctionBudgetArrayRAM : Com :=
  .seq RecoverySurplusTotalRAM.surplusTotalRAM
    (.seq RecoveryBudgetScalarsRAM.correctionBudgetRAM
      (.seq (.assign "vec.n" (.lit 1))
        (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray
          "fe.correction.budget.array")
          (RecoveryScalarArrayRAM.storeSingleton
            "fe.correction.budget" "fe.correction.budget.array"))))

def correctionBudgetArrayCost (n H : ℕ) : ℕ :=
  RecoverySurplusTotalRAM.surplusTotalCost n H +
    (72 * (operandHeight n H).size + 84) + 2 + (33 * 1 + 18) + 21

/-- Height of the exact rational distance budget computed here. -/
theorem correctionBudget_height {n H : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hH : 1 ≤ H) (hY : ∀ i g, Height (Y i g) H) :
    Height (SupportCorrectionLP.correctionBudget Y)
      (operandHeight n H * operandHeight n H) := by
  have hOne : 1 ≤ operandHeight n H := by
    dsimp [operandHeight]
    omega
  have hFactor : 2 * n ≤ operandHeight n H := by
    dsimp [operandHeight]
    omega
  have hFactorHeight : Height (2 * n : ℚ) (operandHeight n H) := by
    simpa using height_nat (2 * n) (operandHeight n H) hFactor hOne
  have hSum := height_mono _ (surplusTotal_height Y hH hY)
    (Nat.le_max_left (surplusHeight n H) (2 * n + 1))
  simpa [SupportCorrectionLP.correctionBudget] using
    height_mul (2 * n : ℚ)
      (∑ i : Fin n, RationalColumnFill.rowSurplusRat Y i)
      (operandHeight n H) (operandHeight n H) hFactorHeight hSum

/-- No row-surplus total or distance budget is assumed in the state. -/
theorem correctionBudgetArrayRAM_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (B : ℕ)
    (hH : 1 ≤ H) (hY : ∀ i g, Height (Y i g) H)
    (hWidth : WordBounds n H B) :
    Spec B
      (fun σ => MatrixRows "ell.shape" Y σ ∧
        Represents "fe.recovery.ones" (List.ofFn (ones n)) σ ∧
        (σ.arrs "ell.normal.s").length = n ∧
        (σ.arrs "ell.normal.n").length = n ∧
        (σ.arrs "ell.normal.d").length = n ∧
        (σ.arrs "ell.u.s").length = n ∧
        (σ.arrs "ell.u.n").length = n ∧
        (σ.arrs "ell.u.d").length = n ∧
        (σ.arrs "fe.column.surplus.s").length = n ∧
        (σ.arrs "fe.column.surplus.n").length = n ∧
        (σ.arrs "fe.column.surplus.d").length = n ∧
        (σ.arrs "fe.correction.budget.array.s").length = 1 ∧
        (σ.arrs "fe.correction.budget.array.n").length = 1 ∧
        (σ.arrs "fe.correction.budget.array.d").length = 1 ∧
        σ.vars "vec.n" = n ∧ σ.vars "fe.n" = n)
      correctionBudgetArrayRAM
      (fun _ τ => Represents "fe.correction.budget.array"
          [SupportCorrectionLP.correctionBudget Y] τ ∧
        Value "fe.correction.budget" (SupportCorrectionLP.correctionBudget Y) τ ∧
        τ.vars "fe.n" = n)
      (correctionBudgetArrayCost n H) := by
  have hB : 1 < B := by have := hWidth.factor; nlinarith
  have hOperandH : 1 ≤ operandHeight n H := by dsimp [operandHeight]; omega
  have hFactor : 2 * n ≤ operandHeight n H := by dsimp [operandHeight]; omega
  have hBudgetB : operandHeight n H * operandHeight n H < B := by
    have := hWidth.factor
    nlinarith
  intro σ ⟨hMatrix, hOnes, hNS, hNN, hND, hUS, hUN, hUD,
    hSS, hSN, hSD, hBS, hBN, hBD, hCount, hnσ⟩
  obtain ⟨υ, hSurplus, hTotal, _, _, _, hnυ⟩ :=
    (RecoverySurplusTotalRAM.surplusTotalRAM_spec
      Y B hH hY hWidth.surplus)
      σ ⟨hMatrix, hOnes, hNS, hNN, hND, hUS, hUN, hUD,
        hSS, hSN, hSD, hCount, hnσ⟩
  obtain ⟨θ, hScale, hBudgetValue, hnθ⟩ :=
    (RecoveryBudgetScalarsRAM.correctionBudgetRAM_spec n
      (∑ i : Fin n, RationalColumnFill.rowSurplusRat Y i)
      B (operandHeight n H) hOperandH hFactor hWidth.factor
      (height_mono _ (surplusTotal_height Y hH hY)
        (Nat.le_max_left (surplusHeight n H) (2 * n + 1))))
      υ ⟨hTotal, hnυ⟩
  have hExactBudget : Value "fe.correction.budget"
      (SupportCorrectionLP.correctionBudget Y) θ := by
    simpa [SupportCorrectionLP.correctionBudget] using hBudgetValue
  let ξ := θ.setVar "vec.n" 1
  have hSetOne : Run B (.assign "vec.n" (.lit 1)) θ ξ 2 := by
    simpa [ξ, Expr.size] using Run.assign (evalB_lit hB)
  have hBeforeZero := hSurplus.seq (hScale.seq hSetOne)
  obtain ⟨ρ, hZero, hZeroArray, _, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B 1 "fe.correction.budget.array" hB hB)
      ξ ⟨by rw [run_array_length hBeforeZero _]; exact hBS,
        by rw [run_array_length hBeforeZero _]; exact hBN,
        by rw [run_array_length hBeforeZero _]; exact hBD,
        by simp [ξ]⟩
  have hBudgetρ : Value "fe.correction.budget"
      (SupportCorrectionLP.correctionBudget Y) ρ := by
    have hKeep := hSetOne.seq hZero
    simpa only [Value,
      hKeep.frame_var ("fe.correction.budget" ++ ".s") (by decide),
      hKeep.frame_var ("fe.correction.budget" ++ ".n") (by decide),
      hKeep.frame_var ("fe.correction.budget" ++ ".d") (by decide)] using hExactBudget
  obtain ⟨τ, hStore, hArray⟩ :=
    (RecoveryScalarArrayRAM.storeSingleton_spec
      "fe.correction.budget" "fe.correction.budget.array"
      (SupportCorrectionLP.correctionBudget Y) B
      (operandHeight n H * operandHeight n H) hB hBudgetB
      (correctionBudget_height Y hH hY)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      ρ ⟨hBudgetρ, hZeroArray⟩
  have hRun : Run B correctionBudgetArrayRAM σ τ (correctionBudgetArrayCost n H) := by
    simpa [correctionBudgetArrayRAM, correctionBudgetArrayCost,
      Nat.add_assoc] using
      hSurplus.seq (hScale.seq (hSetOne.seq (hZero.seq hStore)))
  refine ⟨τ, hRun, hArray, ?_, ?_⟩
  · simpa only [Value,
      hStore.frame_var ("fe.correction.budget" ++ ".s") (by decide),
      hStore.frame_var ("fe.correction.budget" ++ ".n") (by decide),
      hStore.frame_var ("fe.correction.budget" ++ ".d") (by decide)] using hBudgetρ
  · exact (hRun.frame_var _ (by decide)).trans hnσ

end RecoveryCorrectionBudgetRAM
end FairDivision.FE.Hardness
