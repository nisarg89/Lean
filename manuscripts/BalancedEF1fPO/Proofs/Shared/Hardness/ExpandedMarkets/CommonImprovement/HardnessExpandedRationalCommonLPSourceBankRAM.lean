import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPUtilityBankRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalBankPrefixCopyRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Lax109476Proofs.RamZeroArray
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Construct the actual common-gain LP source bank

The physical valuation and allocation arrays are the inputs.  This
fixed program clears the destination, copies the valuation matrix,
and computes every incumbent utility by the counted row-dot loop.
It supplies the exact bank required by the common-LP query producer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds

/-- Initialize, copy matrix values, and calculate the utility tail. -/
def buildCommonSourceBank : Com :=
  .seq (.assign "vec.n" (.var "fe.bank.length"))
    (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray
      "fe.pareto.bank")
      (.seq (.assign "vec.n" (.var "fe.a2"))
        (.seq (RationalBankPrefixCopy.copyPrefix
          "fe.recovery.w" "fe.pareto.bank")
          utilityBankLoop)))

/-- Explicit cost of preparing the common-LP source bank. -/
def commonSourceBankCost (A H : ℕ) : ℕ :=
  2 + (33 * (A * A + A) + 18) + 2 +
    (38 * (A * A) + 6) +
    ((buyerUtilityCost A H + 21 + 4) * A + 6)

/-- All nonconstant common-LP coefficients are computed from the two
represented source matrices by one fixed IMP+ command. -/
theorem buildCommonSourceBank_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ) (B : ℕ)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (cap A H) ^ 2 + 3 < B) :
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
        σ.vars "fe.a" = A ∧
        σ.vars "fe.a2" = A * A ∧
        σ.vars "fe.bank.length" = A * A + A)
      buildCommonSourceBank
      (fun _ τ => Represents "fe.pareto.bank" (sourceBank w x) τ ∧
        Represents "fe.recovery.w" (RationalMatrixRows.flat w) τ ∧
        Represents "fe.recovery.x" (RationalMatrixRows.flat x) τ ∧
        τ.vars "fe.a" = A ∧ τ.vars "fe.a2" = A * A)
      (commonSourceBankCost A H) := by
  have hB : 1 < B := by nlinarith
  have hCapB : cap A H < B := by nlinarith
  have hHB : H < B := (cap_ge A H hH).2.trans_lt hCapB
  have hLengthB : A * A + A < B := by omega
  have hDisjoint : Lax109476Proofs.RamCopy.Disjoint
      "fe.recovery.w" "fe.pareto.bank" := by
    intro s hs t ht
    simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
    rcases hs with rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl <;> decide
  intro σ ⟨hW, hX, hBankS, hBankN, hBankD,
    hRowS, hRowN, hRowD, hA, hA2, hLength⟩
  let υ := σ.setVar "vec.n" (A * A + A)
  have hSetLength : Run B
      (.assign "vec.n" (.var "fe.bank.length")) σ υ 2 := by
    simpa [υ, Expr.size, hLength] using
      Run.assign (evalB_var (B := B) (σ := σ)
        (x := "fe.bank.length") (hLength ▸ hLengthB))
  obtain ⟨θ, hZero, hZeroBank, _, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B (A * A + A) "fe.pareto.bank" hLengthB hB)
      υ ⟨by simpa [υ] using hBankS,
        by simpa [υ] using hBankN,
        by simpa [υ] using hBankD, by simp [υ]⟩
  have hWθ : Represents "fe.recovery.w" (RationalMatrixRows.flat w) θ := by
    rcases hW with ⟨hs, hn, hd⟩
    have hRun := hSetLength.seq hZero
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩
  have hA2θ : θ.vars "fe.a2" = A * A :=
    ((hSetLength.seq hZero).frame_var "fe.a2"
      (by decide)).trans hA2
  let ξ := θ.setVar "vec.n" (A * A)
  have hSetCount : Run B
      (.assign "vec.n" (.var "fe.a2")) θ ξ 2 := by
    simpa [ξ, Expr.size, hA2θ] using
      Run.assign (evalB_var (B := B) (σ := θ)
        (x := "fe.a2") (by rw [hA2θ]; omega))
  obtain ⟨ρ, hCopy, hWρ, hPrefixBank, _⟩ :=
    (RationalBankPrefixCopy.copyPrefix_spec
      "fe.recovery.w" "fe.pareto.bank"
      (fun t : Fin (A * A) =>
        let ig := finProdFinEquiv.symm t
        w ig.1 ig.2)
      A B H hB (by omega) hHB
      (by intro t; exact hw (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
      hDisjoint)
      ξ ⟨by simpa [ξ, RationalMatrixRows.flat, Represents] using hWθ,
        by simpa [ξ, Represents] using hZeroBank,
        by simp [ξ]⟩
  have hPrefixRun := hSetLength.seq
    (hZero.seq (hSetCount.seq hCopy))
  have hWρ' : Represents "fe.recovery.w" (RationalMatrixRows.flat w) ρ := by
    simpa [RationalMatrixRows.flat] using hWρ
  have hXρ : Represents "fe.recovery.x" (RationalMatrixRows.flat x) ρ := by
    rcases hX with ⟨hs, hn, hd⟩
    exact ⟨(hPrefixRun.frame_arr _ (by decide)).trans hs,
      (hPrefixRun.frame_arr _ (by decide)).trans hn,
      (hPrefixRun.frame_arr _ (by decide)).trans hd⟩
  obtain ⟨τ, hUtilities, hBankτ, _, _, hAτ, hA2τ⟩ :=
    (utilityBankLoop_spec w x B hH hw hx hDim hArithmetic)
      ρ ⟨RationalMatrixRows.matrixRows_of_represents _ w ρ hWρ',
        RationalMatrixRows.matrixRows_of_represents _ x ρ hXρ,
        by simpa [RationalMatrixRows.flat] using hPrefixBank,
        by rw [hPrefixRun.frame_arr _ (by decide)]; exact hRowS,
        by rw [hPrefixRun.frame_arr _ (by decide)]; exact hRowN,
        by rw [hPrefixRun.frame_arr _ (by decide)]; exact hRowD,
        (hPrefixRun.frame_var _ (by decide)).trans hA,
        (hPrefixRun.frame_var _ (by decide)).trans hA2⟩
  have hRun : Run B buildCommonSourceBank σ τ
      (commonSourceBankCost A H) := by
    unfold buildCommonSourceBank
    apply (hSetLength.seq (hZero.seq
      (hSetCount.seq (hCopy.seq hUtilities)))).mono
    unfold commonSourceBankCost
    omega
  refine ⟨τ, hRun, hBankτ, ?_, ?_, hAτ, hA2τ⟩
  · rcases hW with ⟨hs, hn, hd⟩
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩
  · rcases hX with ⟨hs, hn, hd⟩
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩

end RationalCommonLP
end FairDivision.FE.Hardness
