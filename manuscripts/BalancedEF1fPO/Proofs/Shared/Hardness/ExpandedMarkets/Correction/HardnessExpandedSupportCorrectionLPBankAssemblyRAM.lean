import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPDescriptor
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalBankPrefixCopyRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalBankSegmentCopyRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Lax109476Proofs.RamZeroArray
import Lax109476Proofs.RamFrame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Assemble the actual correction-LP source bank

The completed first-LP matrix and the computed distance budget are
copied into one initialized bank, in exactly the descriptor's order.
The matrix and budget arrays remain read-only throughout this step.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

private def bankFields : List String := ["fe.n2", "fe.bank.length"]

/-- Initialize, copy all matrix entries, append the distance budget. -/
def assembleCorrectionSourceBank : Com :=
  .seq (.assign "vec.n" (.var "fe.bank.length"))
    (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.pareto.bank")
      (.seq (.assign "vec.n" (.var "fe.n2"))
        (.seq (RationalBankPrefixCopy.copyPrefix "fe.recovery.Y" "fe.pareto.bank")
          (.seq (.assign "vec.n" (.lit 1))
            (.seq (.assign "bank.offset" (.var "fe.n2"))
              (RationalBankSegmentCopy.copySegment
                "fe.correction.budget.array" "fe.pareto.bank"))))))

def correctionBankAssemblyCost (n : ℕ) : ℕ :=
  2 + (33 * (n * n + 1) + 18) +
    2 + (38 * (n * n) + 6) + 2 + 2 + (44 * 1 + 6)

theorem assembleCorrectionSourceBank_spec
    {n H K : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) (B : ℕ)
    (hB : 1 < B) (hLengthB : n * n + 1 < B)
    (hHB : H < B) (hKB : K < B)
    (hY : ∀ i g, Height (Y i g) H) (hBudget : Height budget K) :
    Spec B
      (fun σ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        Represents "fe.correction.budget.array" [budget] σ ∧
        (σ.arrs "fe.pareto.bank.s").length = n * n + 1 ∧
        (σ.arrs "fe.pareto.bank.n").length = n * n + 1 ∧
        (σ.arrs "fe.pareto.bank.d").length = n * n + 1 ∧
        σ.vars "fe.n2" = n * n ∧
        σ.vars "fe.bank.length" = n * n + 1)
      assembleCorrectionSourceBank
      (fun _ τ => Represents "fe.pareto.bank" (sourceBank Y budget) τ)
      (correctionBankAssemblyCost n) := by
  have hZero := spec_with_write_frame bankFields
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B (n * n + 1) "fe.pareto.bank" hLengthB hB)
    (by intro x hx; simp [bankFields] at hx; rcases hx with rfl | rfl <;> decide)
  have hPrefix := spec_with_write_frame bankFields
    (RationalBankPrefixCopy.copyPrefix_spec
      "fe.recovery.Y" "fe.pareto.bank"
      (fun t : Fin (n * n) =>
        let ig := finProdFinEquiv.symm t
        Y ig.1 ig.2)
      1 B H hB (by omega) hHB
      (by intro t; exact hY (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
    (by intro x hx; simp [bankFields] at hx; rcases hx with rfl | rfl <;> decide)
  have hBudgetCopy := spec_with_write_frame bankFields
    (RationalBankSegmentCopy.copySegment_spec
      "fe.correction.budget.array" "fe.pareto.bank"
      (RationalMatrixRows.flat Y) (fun _ : Fin 1 => budget) 0 B K hB
      (by simp [RationalMatrixRows.flat_length]; omega)
      hKB (by intro _; exact hBudget)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
    (by intro x hx; simp [bankFields] at hx; rcases hx with rfl | rfl <;> decide)
  intro σ ⟨hYσ, hBudgetσ, hS, hN, hD, hSquareσ, hLengthσ⟩
  let σ₀ := σ.setVar "vec.n" (n * n + 1)
  have hLengthRun : Run B (.assign "vec.n" (.var "fe.bank.length")) σ σ₀ 2 := by
    simpa [σ₀, Expr.size, hLengthσ] using Run.assign
      (evalB_var (B := B) (σ := σ) (x := "fe.bank.length") (hLengthσ ▸ hLengthB))
  obtain ⟨υ, hZeroRun, hZeroPost, _, _⟩ := hZero σ₀
    ⟨by simpa [σ₀] using hS, by simpa [σ₀] using hN, by simpa [σ₀] using hD, by simp [σ₀]⟩
  have hSquareυ : υ.vars "fe.n2" = n * n :=
    ((hLengthRun.seq hZeroRun).frame_var _ (by decide)).trans hSquareσ
  let υ₀ := υ.setVar "vec.n" (n * n)
  have hSquareRun : Run B (.assign "vec.n" (.var "fe.n2")) υ υ₀ 2 := by
    simpa [υ₀, Expr.size, hSquareυ] using Run.assign
      (evalB_var (B := B) (σ := υ) (x := "fe.n2") (by rw [hSquareυ]; omega))
  have hBeforePrefix := hLengthRun.seq (hZeroRun.seq hSquareRun)
  have hYυ₀ : Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) υ₀ := by
    obtain ⟨hs, hn, hd⟩ := hYσ
    exact ⟨(hBeforePrefix.frame_arr _ (by decide)).trans hs,
      (hBeforePrefix.frame_arr _ (by decide)).trans hn,
      (hBeforePrefix.frame_arr _ (by decide)).trans hd⟩
  obtain ⟨θ, hPrefixRun, hPrefixPost, _, _⟩ := hPrefix υ₀
    ⟨by simpa only [RationalMatrixRows.flat] using hYυ₀,
      by simpa [υ₀, Represents] using hZeroPost.1, by simp [υ₀]⟩
  let θ₀ := θ.setVar "vec.n" 1
  have hOneRun : Run B (.assign "vec.n" (.lit 1)) θ θ₀ 2 := Run.assign (evalB_lit hB)
  have hSquareθ₀ : θ₀.vars "fe.n2" = n * n :=
    ((hBeforePrefix.seq (hPrefixRun.seq hOneRun)).frame_var _ (by decide)).trans hSquareσ
  let θ₁ := θ₀.setVar "bank.offset" (n * n)
  have hOffsetRun : Run B (.assign "bank.offset" (.var "fe.n2")) θ₀ θ₁ 2 := by
    simpa [θ₁, Expr.size, hSquareθ₀] using Run.assign
      (evalB_var (B := B) (σ := θ₀) (x := "fe.n2") (by rw [hSquareθ₀]; omega))
  have hBeforeBudget := hBeforePrefix.seq (hPrefixRun.seq (hOneRun.seq hOffsetRun))
  have hBudgetθ₁ : Represents "fe.correction.budget.array" [budget] θ₁ := by
    obtain ⟨hs, hn, hd⟩ := hBudgetσ
    exact ⟨(hBeforeBudget.frame_arr _ (by decide)).trans hs,
      (hBeforeBudget.frame_arr _ (by decide)).trans hn,
      (hBeforeBudget.frame_arr _ (by decide)).trans hd⟩
  obtain ⟨τ, hBudgetRun, hBudgetPost, _, _⟩ := hBudgetCopy θ₁
    ⟨by simpa [List.ofFn_succ] using hBudgetθ₁,
      by simpa [θ₀, θ₁, Represents, RationalMatrixRows.flat] using hPrefixPost.2.1,
      by simp [θ₀, θ₁], by simp [θ₁, RationalMatrixRows.flat_length]⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa only [assembleCorrectionSourceBank, correctionBankAssemblyCost, Nat.add_assoc] using
      hLengthRun.seq (hZeroRun.seq (hSquareRun.seq (hPrefixRun.seq
        (hOneRun.seq (hOffsetRun.seq hBudgetRun)))))
  · simpa [sourceBank, RationalMatrixRows.flat, List.ofFn_succ] using hBudgetPost.2.1


end SupportCorrectionLP
end FairDivision.FE.Hardness
