import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetHeight
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetScalarsRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Mathlib.Tactic

/-!
# Complete physical budget of the column-completion LP

This fixed pipeline computes the selected deficit and the total row
surplus from the retained allocation, then adds them.  Its initial
state supplies only the source matrix, the previously computed price
mask and ones vector, and allocated workspaces.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryColumnBudgetRAM

open RecoveryBudgetMatrixForm RecoveryBudgetHeight
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE.RAMArrayLengthPreservation

/-- All guards are explicit inequalities on dimension and rational height. -/
structure WordBounds (n H B : ℕ) : Prop where
  deficit : RecoverySelectedDeficitRAM.WordBounds n H B
  surplus : RecoverySurplusTotalRAM.WordBounds n H B
  finish : 2 * (budgetOperandHeight n H) ^ 2 + 3 < B

/-- Calculate both manuscript terms and retain their exact sum. -/
def columnBudgetRAM : Com :=
  .seq RecoverySelectedDeficitRAM.selectedDeficitRAM
    (.seq RecoverySurplusTotalRAM.surplusTotalRAM
      RecoveryBudgetScalarsRAM.columnBudgetRAM)

def columnBudgetCost (n H : ℕ) : ℕ :=
  RecoverySelectedDeficitRAM.selectedDeficitCost n H +
    RecoverySurplusTotalRAM.surplusTotalCost n H +
    (72 * (budgetOperandHeight n H).size + 114)

/-- The actual LP budget is calculated by a single fixed program,
without assuming any precomputed deficit or surplus value. -/
theorem columnBudgetRAM_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (B : ℕ)
    (hH : 1 ≤ H) (hY : ∀ i g, Height (Y i g) H)
    (hWidth : WordBounds n H B) :
    Spec B
      (fun σ => MatrixRows "ell.shape" Y σ ∧
        Represents "fe.column.mask" (List.ofFn (priceMask q)) σ ∧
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
        σ.vars "vec.n" = n ∧ σ.vars "fe.n" = n)
      columnBudgetRAM
      (fun _ τ => Value "fe.column.budget" (SourceColumnLP.surplusBudget Y q) τ ∧
        Value "fe.column.deficit" (SourceColumnLP.selectedDeficit Y q) τ ∧
        Value "fe.column.surplus.total"
          (∑ i : Fin n, RationalColumnFill.rowSurplusRat Y i) τ ∧
        MatrixRows "ell.shape" Y τ ∧
        Represents "fe.recovery.ones" (List.ofFn (ones n)) τ ∧
        τ.vars "fe.n" = n)
      (columnBudgetCost n H) := by
  intro σ ⟨hMatrix, hMask, hOnes, hNS, hNN, hND,
    hUS, hUN, hUD, hSS, hSN, hSD, hCount, hnσ⟩
  obtain ⟨υ, hDeficit, hDυ, hMatrixυ, _, hOnesυ, hCountυ⟩ :=
    (RecoverySelectedDeficitRAM.selectedDeficitRAM_spec
      Y q B hH hY hWidth.deficit)
      σ ⟨hMatrix, hMask, hOnes, hNS, hNN, hND,
        hUS, hUN, hUD, hCount⟩
  obtain ⟨θ, hSurplus, hSθ, hMatrixθ, hOnesθ, _, hnθ⟩ :=
    (RecoverySurplusTotalRAM.surplusTotalRAM_spec
      Y B hH hY hWidth.surplus)
      υ ⟨hMatrixυ, hOnesυ,
        by rw [run_array_length hDeficit _]; exact hNS,
        by rw [run_array_length hDeficit _]; exact hNN,
        by rw [run_array_length hDeficit _]; exact hND,
        by rw [run_array_length hDeficit _]; exact hUS,
        by rw [run_array_length hDeficit _]; exact hUN,
        by rw [run_array_length hDeficit _]; exact hUD,
        by rw [run_array_length hDeficit _]; exact hSS,
        by rw [run_array_length hDeficit _]; exact hSN,
        by rw [run_array_length hDeficit _]; exact hSD,
        hCountυ, (hDeficit.frame_var _ (by decide)).trans hnσ⟩
  have hDθ : Value "fe.column.deficit" (SourceColumnLP.selectedDeficit Y q) θ := by
    simpa only [Value,
      hSurplus.frame_var ("fe.column.deficit" ++ ".s") (by decide),
      hSurplus.frame_var ("fe.column.deficit" ++ ".n") (by decide),
      hSurplus.frame_var ("fe.column.deficit" ++ ".d") (by decide)] using hDυ
  obtain ⟨τ, hFinish, hBudget⟩ :=
    (RecoveryBudgetScalarsRAM.columnBudgetRAM_spec
      (∑ i : Fin n, RationalColumnFill.rowSurplusRat Y i)
      (SourceColumnLP.selectedDeficit Y q) B (budgetOperandHeight n H)
      hWidth.finish
      (height_mono _ (surplusTotal_height Y hH hY)
        (Nat.le_max_left (surplusHeight n H) (deficitHeight n H)))
      (height_mono _ (selectedDeficit_height Y q hH hY)
        (Nat.le_max_right (surplusHeight n H) (deficitHeight n H))))
      θ ⟨hSθ, hDθ⟩
  have hRun : Run B columnBudgetRAM σ τ (columnBudgetCost n H) := by
    simpa [columnBudgetRAM, columnBudgetCost, Nat.add_assoc] using
      hDeficit.seq (hSurplus.seq hFinish)
  refine ⟨τ, hRun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [SourceColumnLP.surplusBudget] using hBudget
  · simpa only [Value,
      hFinish.frame_var ("fe.column.deficit" ++ ".s") (by decide),
      hFinish.frame_var ("fe.column.deficit" ++ ".n") (by decide),
      hFinish.frame_var ("fe.column.deficit" ++ ".d") (by decide)] using hDθ
  · simpa only [Value,
      hFinish.frame_var ("fe.column.surplus.total" ++ ".s") (by decide),
      hFinish.frame_var ("fe.column.surplus.total" ++ ".n") (by decide),
      hFinish.frame_var ("fe.column.surplus.total" ++ ".d") (by decide)] using hSθ
  · intro i
    simpa only [Slice,
      hFinish.frame_arr ("ell.shape" ++ ".s") (by decide),
      hFinish.frame_arr ("ell.shape" ++ ".n") (by decide),
      hFinish.frame_arr ("ell.shape" ++ ".d") (by decide)] using hMatrixθ i
  · rcases hOnesθ with ⟨hs, hn, hd⟩
    exact ⟨(hFinish.frame_arr _ (by decide)).trans hs,
      (hFinish.frame_arr _ (by decide)).trans hn,
      (hFinish.frame_arr _ (by decide)).trans hd⟩
  · exact (hFinish.frame_var _ (by decide)).trans hnθ

end RecoveryColumnBudgetRAM
end FairDivision.FE.Hardness
