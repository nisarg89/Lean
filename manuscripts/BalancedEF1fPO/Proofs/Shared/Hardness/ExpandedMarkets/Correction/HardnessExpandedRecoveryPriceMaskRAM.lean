import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetMatrixForm
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamCenterUpdate
import Lax808846Proofs.Tactic
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Compute the rational nonzero-price mask

The canonical price array already stores reduced rational numerators.
Testing that numerator for zero produces the exact zero/one mask used
by the imported matrix-vector arithmetic.  No rational comparison or
new external mathematical result is required.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryPriceMaskRAM

open RecoveryBudgetMatrixForm
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds

/-- Select a canonical rational zero or one from one canonical price. -/
def readPriceMaskRAM : Com :=
  .seq (loadLeft "fe.recovery.q")
    (.seq (.assign "rat.s" (.lit 0))
      (.seq (.assign "rat.d" (.lit 1))
        (.ite (.eq (.var "left.n") (.lit 0))
          (.assign "rat.n" (.lit 0))
          (.assign "rat.n" (.lit 1)))))

theorem priceMask_height {n : ℕ}
    (q : Fin n → ℚ) (g : Fin n) :
    Height (priceMask q g) 1 := by
  by_cases h : q g = 0
  · norm_num [priceMask, h, Height]
  · norm_num [priceMask, h, Height]

/-- Canonical numerator zero is exactly rational price zero. -/
theorem readPriceMaskRAM_spec {n : ℕ}
    (q : Fin n → ℚ) (g : Fin n) (B H : ℕ)
    (hB : 1 < B) (hnB : n < B) (hHB : H < B)
    (hq : ∀ j, Height (q j) H) :
    Spec B
      (fun σ => Represents "fe.recovery.q" (List.ofFn q) σ ∧
        σ.vars "vec.i" = g.val)
      readPriceMaskRAM
      (fun _ τ => FractionOutput (priceMask q g) τ) 30 := by
  have hNumB : (q g).num.natAbs < B := (hq g).1.trans_lt hHB
  have hValue : Height (List.ofFn q)[g.val] H := by simpa using hq g
  have hLoad := loadLeft_spec B "fe.recovery.q" (List.ofFn q) g.val
    (by simp) hB (g.isLt.trans hnB)
    (hValue.1.trans_lt hHB) (hValue.2.trans_lt hHB)
  have hNumZero : (q g).num.natAbs = 0 ↔ q g = 0 := by
    simp only [Int.natAbs_eq_zero, Rat.num_eq_zero]
  intro σ hσ
  run_vcg [hLoad]
  all_goals clear hLoad
  all_goals simp_all [readPriceMaskRAM, LeftOutput, FractionOutput,
    priceMask, fractionValue, hNumZero]
  all_goals first | omega | aesop

/-- Partial rational price-mask vector and preserved source. -/
def Invariant {n : ℕ} (q : Fin n → ℚ) (σ : Env) : Prop :=
  Represents "fe.recovery.q" (List.ofFn q) σ ∧
  Represents "fe.column.mask"
    (Lax109476Proofs.RamCenterUpdate.filled
      (priceMask q) (σ.vars "fe.mask.i")) σ ∧
  σ.vars "fe.mask.i" ≤ n ∧ σ.vars "fe.n" = n

def maskStep : Com :=
  .seq (.assign "vec.i" (.var "fe.mask.i"))
    (.seq readPriceMaskRAM
      (.seq (storeReduced "fe.column.mask")
        (.assign "fe.mask.i" (.add (.var "fe.mask.i") (.lit 1)))))

def maskLoop : Com :=
  .seq (.assign "fe.mask.i" (.lit 0))
    (.while (.lt (.var "fe.mask.i") (.var "fe.n")) maskStep)

theorem maskStep_spec {n : ℕ}
    (q : Fin n → ℚ) (B H : ℕ)
    (hB : 1 < B) (hnB : n < B) (hHB : H < B)
    (hq : ∀ j, Height (q j) H) :
    Spec B (fun σ => Invariant q σ ∧ σ.vars "fe.mask.i" < n)
      maskStep
      (fun σ τ => Invariant q τ ∧
        τ.vars "fe.mask.i" = σ.vars "fe.mask.i" + 1) 49 := by
  intro σ ⟨⟨hPrices, hMask, hCursor, hnσ⟩, hLt⟩
  let g : Fin n := ⟨σ.vars "fe.mask.i", hLt⟩
  have hgB : g.val < B := g.isLt.trans hnB
  let υ := σ.setVar "vec.i" g.val
  have hIndex : Run B (.assign "vec.i" (.var "fe.mask.i")) σ υ 2 := by
    simpa [υ, Expr.size, g] using
      Run.assign (evalB_var (B := B) (σ := σ)
        (x := "fe.mask.i") (by simpa [g] using hgB))
  obtain ⟨θ, hRead, hFraction⟩ :=
    (readPriceMaskRAM_spec q g B H hB hnB hHB hq)
      υ ⟨by simpa [υ, Represents] using hPrices, by simp [υ]⟩
  have hMaskθ : Represents "fe.column.mask"
      (Lax109476Proofs.RamCenterUpdate.filled (priceMask q) g.val) θ := by
    rcases hMask with ⟨hs, hn, hd⟩
    have hPrefix := hIndex.seq hRead
    exact ⟨(hPrefix.frame_arr _ (by decide)).trans hs,
      (hPrefix.frame_arr _ (by decide)).trans hn,
      (hPrefix.frame_arr _ (by decide)).trans hd⟩
  have hVecIndexθ : θ.vars "vec.i" = g.val :=
    (hRead.frame_var "vec.i" (by decide)).trans (by simp [υ])
  have hHeight := priceMask_height q g
  obtain ⟨ξ, hStore, hStored⟩ :=
    (storeReduced_spec B "fe.column.mask"
      (Lax109476Proofs.RamCenterUpdate.filled (priceMask q) g.val)
      (priceMask q g) g.val
      (by simp [Lax109476Proofs.RamCenterUpdate.filled])
      hB hgB (hHeight.1.trans_lt hB) (hHeight.2.trans_lt hB))
      θ ⟨hMaskθ, hVecIndexθ, hFraction⟩
  have hCursorξ : ξ.vars "fe.mask.i" = g.val :=
    ((hIndex.seq (hRead.seq hStore)).frame_var "fe.mask.i"
      (by decide)).trans rfl
  have hNextB : g.val + 1 < B := lt_of_le_of_lt g.isLt hnB
  let τ := ξ.setVar "fe.mask.i" (g.val + 1)
  have hInc : Run B
      (.assign "fe.mask.i" (.add (.var "fe.mask.i") (.lit 1))) ξ τ 4 := by
    simpa [τ, Expr.size, hCursorξ, Bop.apply_add] using
      Run.assign (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := ξ)
          (x := "fe.mask.i") (hCursorξ ▸ hgB))
        (evalB_lit hB) (by simpa only [hCursorξ, Bop.apply_add] using hNextB))
  have hRun : Run B maskStep σ τ 49 := by
    simpa [maskStep] using hIndex.seq (hRead.seq (hStore.seq hInc))
  have hNext : Represents "fe.column.mask"
      (Lax109476Proofs.RamCenterUpdate.filled
        (priceMask q) (g.val + 1)) ξ := by
    rw [← Lax109476Proofs.RamCenterUpdate.filled_step]
    exact hStored
  refine ⟨τ, hRun, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases hPrices with ⟨hs, hn, hd⟩
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩
  · simpa [τ, Represents] using hNext
  · change g.val + 1 ≤ n
    exact g.isLt
  · exact (hRun.frame_var "fe.n" (by decide)).trans hnσ
  · simp [τ, g]

/-- Produce the complete zero/one mask in one linear counted pass. -/
theorem maskLoop_spec {n : ℕ}
    (q : Fin n → ℚ) (B H : ℕ)
    (hB : 1 < B) (hnB : n < B) (hHB : H < B)
    (hq : ∀ j, Height (q j) H) :
    Spec B
      (fun σ => Represents "fe.recovery.q" (List.ofFn q) σ ∧
        Represents "fe.column.mask" (List.replicate n 0) σ ∧
        σ.vars "fe.n" = n)
      maskLoop
      (fun _ τ => Represents "fe.column.mask" (List.ofFn (priceMask q)) τ ∧
        Represents "fe.recovery.q" (List.ofFn q) τ ∧
        τ.vars "fe.n" = n)
      ((49 + 4) * n + 6) := by
  have hLoop := Spec.forRangeZero "fe.mask.i" "fe.n"
    (Invariant q) n 49 hnB
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
    (maskStep_spec q B H hB hnB hHB hq)
  refine (hLoop.pre ?_).post ?_
  · intro σ ⟨hPrices, hZero, hnσ⟩
    simp_all [Invariant, Represents,
      Lax109476Proofs.RamCenterUpdate.filled_zero]
  · intro σ τ _ ⟨hInv, hCursor⟩
    exact ⟨by simpa [hCursor,
        Lax109476Proofs.RamCenterUpdate.filled_done] using hInv.2.1,
      hInv.1, hInv.2.2.2⟩

end RecoveryPriceMaskRAM
end FairDivision.FE.Hardness
