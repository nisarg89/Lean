import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryLPDimensionsRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPBankAssemblyRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPPhysicalQuery
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDataHeight
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Exact column-completion LP request from computed recovery data

The fixed program computes LP dimensions, assembles its actual source
bank, initializes the flat coefficient array, and emits the precise
solver word.  The cap and budget inputs are the literal outputs of the
preceding physical recovery arithmetic.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- One fixed full query program for every source dimension. -/
def columnLPQueryFromDataRAM : Com :=
  .seq prepareColumnDimensionsRAM
    (.seq assembleColumnSourceBank
      (.seq (.assign "vec.n" (.var "build.count"))
        (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray
          "fe.column.lp") columnLPPhysicalQuery)))

def columnLPQueryFromDataCost (n : ℕ) : ℕ :=
  36 + columnBankAssemblyCost n + 2 +
    (33 * entryCount n + 18) +
    ((549 + 4) * entryCount n + 6 + (35 * entryCount n + 12))

theorem columnLPQueryFromDataRAM_spec
    {n HY HQ HM : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (M : ℚ) (B : ℕ)
    (hWidth : ColumnClassifierWidth n B)
    (hHeight : queryHeight HY HQ (priceCapHeight q HY HQ HM)
      (budgetHeight q HY) < B)
    (hCount : entryCount n < B)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ) (hM : Height M HM) :
    Spec B
      (fun σ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        Represents "fe.recovery.q" (List.ofFn q) σ ∧
        Represents "fe.column.cap" (List.ofFn (rowPriceCap Y q M)) σ ∧
        Represents "fe.column.budget.array" [surplusBudget Y q] σ ∧
        σ.arrs "fe.allowed" = SupportCorrectionLP.allowedWordArray allowed ∧
        (σ.arrs "fe.pareto.bank.s").length = n * n + n + n + 1 ∧
        (σ.arrs "fe.pareto.bank.n").length = n * n + n + n + 1 ∧
        (σ.arrs "fe.pareto.bank.d").length = n * n + n + n + 1 ∧
        (σ.arrs "fe.column.lp.s").length = entryCount n ∧
        (σ.arrs "fe.column.lp.n").length = entryCount n ∧
        (σ.arrs "fe.column.lp.d").length = entryCount n ∧
        σ.vars "fe.n" = n)
      columnLPQueryFromDataRAM
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram (program allowed Y q M))
      (columnLPQueryFromDataCost n) := by
  have hLinear : entryCount n + n * n + n + 16 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  have hB : 1 < B := by omega
  have hLengthB : n * n + n + n + 1 < B := by nlinarith [hWidth.bound]
  have hYB : HY < B := by dsimp [queryHeight] at hHeight; omega
  have hqB : HQ < B := by dsimp [queryHeight] at hHeight; omega
  have hCapB : priceCapHeight q HY HQ HM < B := by
    dsimp [queryHeight] at hHeight
    omega
  have hBudgetB : budgetHeight q HY < B := by
    dsimp [queryHeight] at hHeight
    omega
  intro σ ⟨hYσ, hqσ, hCaps, hBudget, hAllowed,
    hBS, hBN, hBD, hQS, hQN, hQD, hnσ⟩
  obtain ⟨υ, hDimensions, hnυ, hmυ, hn2υ, hRowsυ,
    hSplitυ, hCountυ, hLengthυ⟩ :=
    (prepareColumnDimensionsRAM_spec n B hWidth) σ hnσ
  have hYυ : Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) υ := by
    rcases hYσ with ⟨hs, hn, hd⟩
    exact ⟨(hDimensions.frame_arr _ (by decide)).trans hs,
      (hDimensions.frame_arr _ (by decide)).trans hn,
      (hDimensions.frame_arr _ (by decide)).trans hd⟩
  have hqυ : Represents "fe.recovery.q" (List.ofFn q) υ := by
    rcases hqσ with ⟨hs, hn, hd⟩
    exact ⟨(hDimensions.frame_arr _ (by decide)).trans hs,
      (hDimensions.frame_arr _ (by decide)).trans hn,
      (hDimensions.frame_arr _ (by decide)).trans hd⟩
  have hCapsυ : Represents "fe.column.cap" (List.ofFn (rowPriceCap Y q M)) υ := by
    rcases hCaps with ⟨hs, hn, hd⟩
    exact ⟨(hDimensions.frame_arr _ (by decide)).trans hs,
      (hDimensions.frame_arr _ (by decide)).trans hn,
      (hDimensions.frame_arr _ (by decide)).trans hd⟩
  have hBudgetυ : Represents "fe.column.budget.array" [surplusBudget Y q] υ := by
    rcases hBudget with ⟨hs, hn, hd⟩
    exact ⟨(hDimensions.frame_arr _ (by decide)).trans hs,
      (hDimensions.frame_arr _ (by decide)).trans hn,
      (hDimensions.frame_arr _ (by decide)).trans hd⟩
  obtain ⟨θ, hBank, hComputedBank⟩ :=
    (assembleColumnSourceBank_spec Y q M B hB hLengthB
      hYB hqB hCapB hBudgetB hY hq
      (rowPriceCap_height Y q M hY hq hM)
      (surplusBudget_height Y q hY))
      υ ⟨hYυ, hqυ, hCapsυ, hBudgetυ,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBS,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBN,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBD,
        hnυ, hn2υ, hLengthυ⟩
  have hBankPrep := hDimensions.seq hBank
  have hContextθ : ColumnProducerContext allowed Y q M θ := by
    exact ⟨hComputedBank,
      (hBankPrep.frame_arr _ (by decide)).trans hAllowed,
      (hBank.frame_var _ (by decide)).trans hnυ,
      (hBank.frame_var _ (by decide)).trans hmυ,
      (hBank.frame_var _ (by decide)).trans hn2υ,
      (hBank.frame_var _ (by decide)).trans hRowsυ,
      (hBank.frame_var _ (by decide)).trans hSplitυ,
      (hBank.frame_var _ (by decide)).trans hCountυ⟩
  have hCountθ : θ.vars "build.count" = entryCount n :=
    (hBank.frame_var _ (by decide)).trans hCountυ
  let ξ := θ.setVar "vec.n" (entryCount n)
  have hSetCount : Run B
      (.assign "vec.n" (.var "build.count")) θ ξ 2 := by
    simpa [ξ, Expr.size, hCountθ] using
      Run.assign (evalB_var (B := B) (σ := θ)
        (x := "build.count") (hCountθ ▸ hCount))
  obtain ⟨ρ, hZero, hZeroQuery, _, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B (entryCount n) "fe.column.lp" hCount hB)
      ξ ⟨by simpa [ξ, hBankPrep.frame_arr "fe.column.lp.s" (by decide)] using hQS,
        by simpa [ξ, hBankPrep.frame_arr "fe.column.lp.n" (by decide)] using hQN,
        by simpa [ξ, hBankPrep.frame_arr "fe.column.lp.d" (by decide)] using hQD,
        by simp [ξ]⟩
  have hContextρ : ColumnProducerContext allowed Y q M ρ :=
    ExpandedLPProducer.context_frame
      (sourceBank Y q M) (SupportCorrectionLP.allowedWordArray allowed)
      n (Fintype.card (Constraint n)) (Fintype.card (Variable n)) (entryCount n)
      (hSetCount.seq hZero) hContextθ
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨τ, hQuery, hOut⟩ :=
    (columnLPPhysicalQuery_spec allowed Y q M B
      hWidth hHeight hCount hY hq hM) ρ ⟨hZeroQuery, hContextρ⟩
  have hPrep := hDimensions.seq (hBank.seq (hSetCount.seq hZero))
  refine ⟨τ, ?_, ?_⟩
  · simpa [columnLPQueryFromDataRAM, columnLPQueryFromDataCost,
      Nat.add_assoc] using
      hDimensions.seq (hBank.seq (hSetCount.seq (hZero.seq hQuery)))
  · change τ.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram (program allowed Y q M)
    exact hOut.trans (congrArg (· ++ Lax109476.RationalEncoding.encodeProgram
      (program allowed Y q M)) (hPrep.out_eq (by decide)))

end SourceColumnLP
end FairDivision.FE.Hardness
