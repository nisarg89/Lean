import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryLPDimensionsRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPBankAssemblyRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPPhysicalQuery
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Exact correction-LP request from the matrix and computed budget

This fixed program computes dimensions, constructs the actual source
bank, initializes the flat LP array, fills it, and writes the exact
solver request.  Its inputs are represented recovery data and the
allowed-edge table; no coefficient bank is assumed to appear initially.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- One fixed command for the entire correction LP query. -/
def correctionLPQueryFromDataRAM : Com :=
  .seq prepareCorrectionDimensionsRAM
    (.seq assembleCorrectionSourceBank
      (.seq (.assign "vec.n" (.var "build.count"))
        (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray
          "fe.correction.lp") correctionLPPhysicalQuery)))

def correctionLPQueryFromDataCost (n : ℕ) : ℕ :=
  32 + correctionBankAssemblyCost n + 2 +
    (33 * entryCount n + 18) +
    ((519 + 4) * entryCount n + 6 + (35 * entryCount n + 12))

theorem correctionLPQueryFromDataRAM_spec {n H K : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) (B : ℕ)
    (hWidth : CorrectionClassifierWidth n B)
    (hHeight : queryHeight H K < B) (hCount : entryCount n < B)
    (hY : ∀ i g, Height (Y i g) H) (hBudget : Height budget K) :
    Spec B
      (fun σ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        Represents "fe.correction.budget.array" [budget] σ ∧
        σ.arrs "fe.allowed" = allowedWordArray allowed ∧
        (σ.arrs "fe.pareto.bank.s").length = n * n + 1 ∧
        (σ.arrs "fe.pareto.bank.n").length = n * n + 1 ∧
        (σ.arrs "fe.pareto.bank.d").length = n * n + 1 ∧
        (σ.arrs "fe.correction.lp.s").length = entryCount n ∧
        (σ.arrs "fe.correction.lp.n").length = entryCount n ∧
        (σ.arrs "fe.correction.lp.d").length = entryCount n ∧
        σ.vars "fe.n" = n)
      correctionLPQueryFromDataRAM
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram (program allowed Y budget))
      (correctionLPQueryFromDataCost n) := by
  have hLinear : entryCount n + n * n + n + 12 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  have hB : 1 < B := by omega
  have hLengthB : n * n + 1 < B := by nlinarith [hWidth.bound]
  have hHB : H < B := by dsimp [queryHeight] at hHeight; omega
  have hKB : K < B := by dsimp [queryHeight] at hHeight; omega
  intro σ ⟨hYσ, hBudgetσ, hAllowed, hBS, hBN, hBD,
    hQS, hQN, hQD, hnσ⟩
  obtain ⟨υ, hDimensions, hnυ, hmυ, hn2υ, hRowsυ,
    hSplitυ, hCountυ, hLengthυ⟩ :=
    (prepareCorrectionDimensionsRAM_spec n B hWidth) σ hnσ
  have hYυ : Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) υ := by
    rcases hYσ with ⟨hs, hn, hd⟩
    exact ⟨(hDimensions.frame_arr _ (by decide)).trans hs,
      (hDimensions.frame_arr _ (by decide)).trans hn,
      (hDimensions.frame_arr _ (by decide)).trans hd⟩
  have hBudgetυ : Represents "fe.correction.budget.array" [budget] υ := by
    rcases hBudgetσ with ⟨hs, hn, hd⟩
    exact ⟨(hDimensions.frame_arr _ (by decide)).trans hs,
      (hDimensions.frame_arr _ (by decide)).trans hn,
      (hDimensions.frame_arr _ (by decide)).trans hd⟩
  obtain ⟨θ, hBank, hComputedBank⟩ :=
    (assembleCorrectionSourceBank_spec Y budget B hB hLengthB
      hHB hKB hY hBudget)
      υ ⟨hYυ, hBudgetυ,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBS,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBN,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBD,
        hn2υ, hLengthυ⟩
  have hBankPrep := hDimensions.seq hBank
  have hContextθ : CorrectionProducerContext allowed Y budget θ := by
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
      B (entryCount n) "fe.correction.lp" hCount hB)
      ξ ⟨by simpa [ξ, hBankPrep.frame_arr "fe.correction.lp.s" (by decide)] using hQS,
        by simpa [ξ, hBankPrep.frame_arr "fe.correction.lp.n" (by decide)] using hQN,
        by simpa [ξ, hBankPrep.frame_arr "fe.correction.lp.d" (by decide)] using hQD,
        by simp [ξ]⟩
  have hContextρ : CorrectionProducerContext allowed Y budget ρ :=
    ExpandedLPProducer.context_frame
      (sourceBank Y budget) (allowedWordArray allowed)
      n (Fintype.card (Constraint n)) (Fintype.card (Variable n)) (entryCount n)
      (hSetCount.seq hZero) hContextθ
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨τ, hQuery, hOut⟩ :=
    (correctionLPPhysicalQuery_spec allowed Y budget B
      hWidth hHeight hCount hY hBudget) ρ ⟨hZeroQuery, hContextρ⟩
  have hPrep := hDimensions.seq (hBank.seq (hSetCount.seq hZero))
  refine ⟨τ, ?_, ?_⟩
  · simpa [correctionLPQueryFromDataRAM, correctionLPQueryFromDataCost,
      Nat.add_assoc] using
      hDimensions.seq (hBank.seq (hSetCount.seq (hZero.seq hQuery)))
  · change τ.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram (program allowed Y budget)
    exact hOut.trans (congrArg (· ++ Lax109476.RationalEncoding.encodeProgram
      (program allowed Y budget)) (hPrep.out_eq (by decide)))

end SupportCorrectionLP
end FairDivision.FE.Hardness
