import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPDimensionsRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPSourceBankRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPPhysicalQuery
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Common-gain LP query from the actual two rational matrices

This joins scalar preparation, the computed valuation/utility bank,
flat-array initialization, the fixed classifier loop, and the exact
Lax serializer.  The initial state contains only the two source
matrices, the buyer count, and allocated array capacities.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds

/-- One size-independent physical common-LP request program. -/
def commonLPQueryFromMatricesRAM : Com :=
  .seq prepareCommonDimensionsRAM
    (.seq buildCommonSourceBank
      (.seq (.assign "vec.n" (.var "build.count"))
        (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray
          "fe.common.lp") commonLPPhysicalQuery)))

def commonLPQueryFromMatricesCost (A H : ℕ) : ℕ :=
  32 + commonSourceBankCost A H + 2 +
    (33 * entryCount A + 18) +
    ((419 + 4) * entryCount A + 6 +
      (35 * entryCount A + 12))

/-- The full physical writer produces the exact common-gain solver
request, with no precomputed utility or coefficient array assumed. -/
theorem commonLPQueryFromMatricesRAM_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ) (B : ℕ)
    (hWidth : CommonClassifierWidth A B)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H)
    (hArithmetic : 2 * (cap A H) ^ 2 + 3 < B)
    (hHeight : queryHeight A H < B)
    (hCount : entryCount A < B) :
    Spec B
      (fun σ =>
        Represents "fe.recovery.w" (RationalMatrixRows.flat w) σ ∧
        Represents "fe.recovery.x" (RationalMatrixRows.flat x) σ ∧
        (σ.arrs "fe.pareto.bank.s").length = A * A + A ∧
        (σ.arrs "fe.pareto.bank.n").length = A * A + A ∧
        (σ.arrs "fe.pareto.bank.d").length = A * A + A ∧
        (σ.arrs "fe.common.xrow.s").length = A ∧
        (σ.arrs "fe.common.xrow.n").length = A ∧
        (σ.arrs "fe.common.xrow.d").length = A ∧
        (σ.arrs "fe.common.lp.s").length = entryCount A ∧
        (σ.arrs "fe.common.lp.n").length = entryCount A ∧
        (σ.arrs "fe.common.lp.d").length = entryCount A ∧
        σ.vars "fe.a" = A)
      commonLPQueryFromMatricesRAM
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram (program w x))
      (commonLPQueryFromMatricesCost A H) := by
  have hB : 1 < B := by nlinarith [hWidth.bound]
  have hDim : A * A + A + 1 < B := by nlinarith [hWidth.bound]
  intro σ ⟨hW, hX, hBankS, hBankN, hBankD,
    hRowS, hRowN, hRowD, hQueryS, hQueryN, hQueryD, hA⟩
  obtain ⟨υ, hDimensions, hnυ, hmυ, hAυ,
    hA2υ, hTwoAυ, hRowsυ, hSplitυ, hCountυ, hLengthυ⟩ :=
    (prepareCommonDimensionsRAM_spec A B hWidth) σ hA
  have hWυ : Represents "fe.recovery.w" (RationalMatrixRows.flat w) υ := by
    rcases hW with ⟨hs, hn, hd⟩
    exact ⟨(hDimensions.frame_arr _ (by decide)).trans hs,
      (hDimensions.frame_arr _ (by decide)).trans hn,
      (hDimensions.frame_arr _ (by decide)).trans hd⟩
  have hXυ : Represents "fe.recovery.x" (RationalMatrixRows.flat x) υ := by
    rcases hX with ⟨hs, hn, hd⟩
    exact ⟨(hDimensions.frame_arr _ (by decide)).trans hs,
      (hDimensions.frame_arr _ (by decide)).trans hn,
      (hDimensions.frame_arr _ (by decide)).trans hd⟩
  obtain ⟨θ, hBank, hComputedBank, _, _, hAθ, hA2θ⟩ :=
    (buildCommonSourceBank_spec w x B hH hw hx hDim hArithmetic)
      υ ⟨hWυ, hXυ,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBankS,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBankN,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hBankD,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hRowS,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hRowN,
        by rw [hDimensions.frame_arr _ (by decide)]; exact hRowD,
        hAυ, hA2υ, hLengthυ⟩
  have hContextθ : CommonProducerContext w x θ := by
    exact ⟨hComputedBank,
      (hBank.frame_var _ (by decide)).trans hnυ,
      (hBank.frame_var _ (by decide)).trans hmυ,
      hAθ, hA2θ,
      (hBank.frame_var _ (by decide)).trans hTwoAυ,
      (hBank.frame_var _ (by decide)).trans hRowsυ,
      (hBank.frame_var _ (by decide)).trans hSplitυ,
      (hBank.frame_var _ (by decide)).trans hCountυ⟩
  have hCountθ : θ.vars "build.count" = entryCount A :=
    (hBank.frame_var _ (by decide)).trans hCountυ
  let ξ := θ.setVar "vec.n" (entryCount A)
  have hSetCount : Run B
      (.assign "vec.n" (.var "build.count")) θ ξ 2 := by
    simpa [ξ, Expr.size, hCountθ] using
      Run.assign (evalB_var (B := B) (σ := θ)
        (x := "build.count") (hCountθ ▸ hCount))
  have hBankPrep := hDimensions.seq hBank
  obtain ⟨ρ, hZero, hZeroQuery, _, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B (entryCount A) "fe.common.lp" hCount hB)
      ξ ⟨by rw [show ξ.arrs ("fe.common.lp" ++ ".s") = θ.arrs ("fe.common.lp" ++ ".s") by rfl,
          hBankPrep.frame_arr _ (by decide)]; exact hQueryS,
        by rw [show ξ.arrs ("fe.common.lp" ++ ".n") = θ.arrs ("fe.common.lp" ++ ".n") by rfl,
          hBankPrep.frame_arr _ (by decide)]; exact hQueryN,
        by rw [show ξ.arrs ("fe.common.lp" ++ ".d") = θ.arrs ("fe.common.lp" ++ ".d") by rfl,
          hBankPrep.frame_arr _ (by decide)]; exact hQueryD,
        by simp [ξ]⟩
  have hContextρ : CommonProducerContext w x ρ :=
    commonContext_frame w x (hSetCount.seq hZero) hContextθ
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨τ, hQuery, hOut⟩ :=
    (commonLPPhysicalQuery_spec w x B hWidth hHeight
      hCount hH hw hx) ρ ⟨hZeroQuery, hContextρ⟩
  have hPrep := hDimensions.seq
    (hBank.seq (hSetCount.seq hZero))
  refine ⟨τ, ?_, ?_⟩
  · simpa [commonLPQueryFromMatricesRAM,
      commonLPQueryFromMatricesCost, Nat.add_assoc] using
      hDimensions.seq (hBank.seq
        (hSetCount.seq (hZero.seq hQuery)))
  · change τ.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram (program w x)
    exact hOut.trans (congrArg (· ++ Lax109476.RationalEncoding.encodeProgram (program w x))
      (hPrep.out_eq (by decide)))

end RationalCommonLP
end FairDivision.FE.Hardness
