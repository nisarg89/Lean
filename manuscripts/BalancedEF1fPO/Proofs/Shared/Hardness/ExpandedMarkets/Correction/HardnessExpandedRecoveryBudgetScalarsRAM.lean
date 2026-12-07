import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetMatrixForm
import Lax109476Proofs.RamRationalScalars
import Lax109476Proofs.RamFractionInterface
import Lax808846Proofs.Tactic
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Final scalar arithmetic for both recovery LP budgets

The column LP adds the computed surplus total and selected deficit.
The correction LP multiplies the surplus total by the exact integer
`2n`.  The arithmetic is supplied by the imported rational primitives.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryBudgetScalarsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- Save the exact budget of the column-completion LP. -/
def columnBudgetRAM : Com :=
  .seq (readLeft "fe.column.surplus.total")
    (.seq (readRight "fe.column.deficit")
      (.seq Lax109476Proofs.RamRational.addFraction
        (save "fe.column.budget")))

theorem columnBudgetRAM_spec (S D : ℚ) (B H : ℕ)
    (hArithmetic : 2 * H ^ 2 + 3 < B)
    (hS : Height S H) (hD : Height D H) :
    Spec B
      (fun σ => Value "fe.column.surplus.total" S σ ∧
        Value "fe.column.deficit" D σ)
      columnBudgetRAM
      (fun _ τ => Value "fe.column.budget" (S + D) τ)
      (72 * H.size + 114) := by
  have hB : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hSum := height_add S D H H hS hD
  have hSumB : 2 * H * H < B := by nlinarith
  intro σ ⟨hSσ, hDσ⟩
  obtain ⟨υ, hReadS, hLeft⟩ :=
    (readLeft_spec B "fe.column.surplus.total" S hB
      (hS.1.trans_lt hHB) (hS.2.trans_lt hHB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) σ hSσ
  have hDυ : Value "fe.column.deficit" D υ := by
    simpa only [Value,
      hReadS.frame_var ("fe.column.deficit" ++ ".s") (by decide),
      hReadS.frame_var ("fe.column.deficit" ++ ".n") (by decide),
      hReadS.frame_var ("fe.column.deficit" ++ ".d") (by decide)] using hDσ
  obtain ⟨θ, hReadD, hRight⟩ :=
    (readRight_spec B "fe.column.deficit" D hB
      (hD.1.trans_lt hHB) (hD.2.trans_lt hHB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) υ hDυ
  have hLeftθ : LeftValue S θ := by
    simpa only [LeftValue,
      hReadD.frame_var "left.s" (by decide),
      hReadD.frame_var "left.n" (by decide),
      hReadD.frame_var "left.d" (by decide)] using hLeft
  obtain ⟨ξ, hAdd, hFraction⟩ :=
    (add_spec B H S D hArithmetic hS hD) θ ⟨hLeftθ, hRight⟩
  obtain ⟨τ, hSave, hBudget⟩ :=
    (save_spec B "fe.column.budget" (S + D) hB
      (hSum.1.trans_lt hSumB) (hSum.2.trans_lt hSumB)
      (by
        intro s hs t ht
        simp at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) ξ hFraction
  have hCost : 6 + (6 + ((72 * H.size + 96) + 6)) = 72 * H.size + 114 := by omega
  exact ⟨τ, by simpa only [columnBudgetRAM, hCost] using
    (hReadS.seq (hReadD.seq (hAdd.seq hSave))), hBudget⟩

/-- Canonical right-operand triple for the integer factor `2n`. -/
def rightTwoNRAM : Com :=
  .seq (.assign "right.s" (.lit 0))
    (.seq (.assign "right.n" (.mul (.lit 2) (.var "fe.n")))
      (.assign "right.d" (.lit 1)))

theorem rightTwoNRAM_spec (n B : ℕ)
    (hB : 2 < B) (hnB : n < B) (hFactorB : 2 * n < B) :
    Spec B (fun σ => σ.vars "fe.n" = n) rightTwoNRAM
      (fun _ τ => RightValue (2 * n : ℚ) τ) 8 := by
  intro σ hnσ
  run_vcg
  all_goals simp_all [RightValue, Lax109476Proofs.RamRational.fractionValue]
  all_goals
    have hCast : (2 * n : ℚ) = ((2 * n : ℕ) : ℚ) := by push_cast; rfl
    simp only [hCast, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, eq_self, and_self]

/-- Save the exact `2n`-scaled surplus distance budget. -/
def correctionBudgetRAM : Com :=
  .seq (readLeft "fe.column.surplus.total")
    (.seq rightTwoNRAM
      (.seq Lax109476Proofs.RamRational.multiplyFraction
        (save "fe.correction.budget")))

theorem correctionBudgetRAM_spec
    (n : ℕ) (S : ℚ) (B H : ℕ)
    (hH : 1 ≤ H) (hFactor : 2 * n ≤ H)
    (hArithmetic : 2 * H ^ 2 + 3 < B)
    (hS : Height S H) :
    Spec B
      (fun σ => Value "fe.column.surplus.total" S σ ∧
        σ.vars "fe.n" = n)
      correctionBudgetRAM
      (fun _ τ => Value "fe.correction.budget" ((2 * n : ℚ) * S) τ ∧
        τ.vars "fe.n" = n)
      (72 * H.size + 84) := by
  have hB : 2 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hFactorHeight : Height (2 * n : ℚ) H := by
    simpa using height_nat (2 * n) H hFactor hH
  have hProduct := height_mul S (2 * n : ℚ) H H hS hFactorHeight
  have hProductB : H * H < B := by nlinarith
  intro σ ⟨hSσ, hnσ⟩
  obtain ⟨υ, hReadS, hLeft⟩ :=
    (readLeft_spec B "fe.column.surplus.total" S (by omega)
      (hS.1.trans_lt hHB) (hS.2.trans_lt hHB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) σ hSσ
  have hnυ : υ.vars "fe.n" = n :=
    (hReadS.frame_var _ (by decide)).trans hnσ
  obtain ⟨θ, hFactorRun, hRight⟩ :=
    (rightTwoNRAM_spec n B hB (by omega) (hFactor.trans_lt hHB)) υ hnυ
  have hLeftθ : LeftValue S θ := by
    simpa only [LeftValue,
      hFactorRun.frame_var "left.s" (by decide),
      hFactorRun.frame_var "left.n" (by decide),
      hFactorRun.frame_var "left.d" (by decide)] using hLeft
  obtain ⟨ξ, hMultiply, hFraction⟩ :=
    (multiply_spec B H S (2 * n : ℚ)
      hArithmetic hS hFactorHeight) θ ⟨hLeftθ, hRight⟩
  obtain ⟨τ, hSave, hBudget⟩ :=
    (save_spec B "fe.correction.budget" (S * (2 * n : ℚ)) (by omega)
      (hProduct.1.trans_lt hProductB) (hProduct.2.trans_lt hProductB)
      (by
        intro s hs t ht
        simp at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) ξ hFraction
  have hRun : Run B correctionBudgetRAM σ τ (72 * H.size + 84) := by
    have hCost : 6 + (8 + ((72 * H.size + 64) + 6)) = 72 * H.size + 84 := by omega
    simpa only [correctionBudgetRAM, hCost] using
      hReadS.seq (hFactorRun.seq (hMultiply.seq hSave))
  exact ⟨τ, hRun, by simpa [mul_comm] using hBudget,
    (hRun.frame_var _ (by decide)).trans hnσ⟩

end RecoveryBudgetScalarsRAM
end FairDivision.FE.Hardness
