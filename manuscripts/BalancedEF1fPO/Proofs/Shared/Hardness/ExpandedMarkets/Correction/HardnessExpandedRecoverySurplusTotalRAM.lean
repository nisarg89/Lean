import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoverySurplusVectorRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryMatrixVectorRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryVectorSumRAM
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Compute the actual total row surplus

The imported matrix-vector routine computes row masses by multiplying
by the ones vector.  The canonical positive-part pass converts those
masses to surpluses, and the imported dot product sums the surplus
vector.  Every intermediate array is initialized by the physical
program before it is used.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoverySurplusTotalRAM

open RecoveryBudgetMatrixForm RecoverySurplusVectorRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RamMatrixVector
open Lax109476Proofs.RationalArithmeticBounds
open scoped Matrix

/-- Word guards for row masses, scalar surpluses, and their final sum. -/
structure WordBounds (n H B : ℕ) : Prop where
  dimensions : n + n + n * n + 1 < B
  mass : 2 * (cap n H) ^ 2 + 3 < B
  total : 2 * (cap n (2 * cap n H)) ^ 2 + 3 < B

/-- No row mass or surplus is supplied to the initial state. -/
def surplusTotalRAM : Com :=
  .seq (RecoveryMatrixVectorRAM.applyRecoveryVector "fe.recovery.ones")
    (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.column.surplus")
      (.seq surplusLoop
        (RecoveryVectorSumRAM.sumVector
          "fe.column.surplus" "fe.column.surplus.total")))

def surplusTotalCost (n H : ℕ) : ℕ :=
  ((71 * n + 24) + (33 * n + 18 +
    (((4 + ((144 * (cap n H).size + 216 + 4) * n + 12) + 21 + 4) + 4) * n + 8))) +
    (33 * n + 18) +
    ((72 * (cap n H).size + 160 + 4) * n + 6) +
    (((144 * (cap n (2 * cap n H)).size + 210 + 4) * n + 12) + 12)

/-- The resulting scalar is precisely the rational row-surplus total
used by both manuscript recovery budgets. -/
theorem surplusTotalRAM_spec {n H : ℕ}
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
        σ.vars "vec.n" = n ∧ σ.vars "fe.n" = n)
      surplusTotalRAM
      (fun _ τ => Value "fe.column.surplus.total"
          (∑ i : Fin n, RationalColumnFill.rowSurplusRat Y i) τ ∧
        MatrixRows "ell.shape" Y τ ∧
        Represents "fe.recovery.ones" (List.ofFn (ones n)) τ ∧
        τ.vars "vec.n" = n ∧ τ.vars "fe.n" = n)
      (surplusTotalCost n H) := by
  have hnB : n < B := by have := hWidth.dimensions; omega
  have hB : 1 < B := by have := hWidth.mass; nlinarith
  have hMassH : 1 ≤ cap n H := hH.trans (cap_ge n H hH).2
  have hSurplusH : 1 ≤ 2 * cap n H := by omega
  have hOnes : ∀ g : Fin n, Height (ones n g) H := by
    intro g
    exact height_nat 1 H hH hH
  have hMass : ∀ i : Fin n, Height ((Y *ᵥ ones n) i) (cap n H) :=
    mulVec_height n H Y (ones n) hH hY hOnes
  have hSurplusIdentity : surplusValue (Y *ᵥ ones n) =
      RationalColumnFill.rowSurplusRat Y := by
    funext i
    simp [surplusValue, RationalColumnFill.rowSurplusRat, mulVec_ones]
  have hSurplus : ∀ i : Fin n,
      Height (RationalColumnFill.rowSurplusRat Y i) (2 * cap n H) := by
    intro i
    rw [← hSurplusIdentity]
    exact RecoveryRowSurplusRAM.rowSurplus_height
      ((Y *ᵥ ones n) i) (cap n H) hMassH (hMass i)
  intro σ ⟨hMatrix, hOnesσ, hNS, hNN, hND,
    hUS, hUN, hUD, hSS, hSN, hSD, hCount, hnσ⟩
  obtain ⟨υ, hApply, hMassArray, _, hCountυ⟩ :=
    (RecoveryMatrixVectorRAM.applyRecoveryVector_spec
      Y (ones n) "fe.recovery.ones" B hH hY hOnes
      hWidth.dimensions hWidth.mass
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      σ ⟨hMatrix, hOnesσ, hNS, hNN, hND, hUS, hUN, hUD, hCount⟩
  obtain ⟨θ, hZero, hZeroSurplus, _, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B n "fe.column.surplus" hnB hB)
      υ ⟨by rw [hApply.frame_arr _ (by decide)]; exact hSS,
        by rw [hApply.frame_arr _ (by decide)]; exact hSN,
        by rw [hApply.frame_arr _ (by decide)]; exact hSD,
        hCountυ⟩
  have hMassθ : Represents "ell.u" (List.ofFn (Y *ᵥ ones n)) θ := by
    rcases hMassArray with ⟨hs, hn, hd⟩
    exact ⟨(hZero.frame_arr _ (by decide)).trans hs,
      (hZero.frame_arr _ (by decide)).trans hn,
      (hZero.frame_arr _ (by decide)).trans hd⟩
  have hnθ : θ.vars "fe.n" = n :=
    ((hApply.seq hZero).frame_var _ (by decide)).trans hnσ
  obtain ⟨ξ, hSurplusLoop, hSurplusArray, _, _⟩ :=
    (surplusLoop_spec (Y *ᵥ ones n) B (cap n H)
      hMassH hnB hWidth.mass hMass) θ ⟨hMassθ, hZeroSurplus, hnθ⟩
  have hSurplusξ : Represents "fe.column.surplus"
      (List.ofFn (RationalColumnFill.rowSurplusRat Y)) ξ := by
    simpa [hSurplusIdentity] using hSurplusArray
  have hThroughSurplus := hApply.seq (hZero.seq hSurplusLoop)
  have hOnesξ : Represents "fe.recovery.ones" (List.ofFn (ones n)) ξ := by
    rcases hOnesσ with ⟨hs, hn, hd⟩
    exact ⟨(hThroughSurplus.frame_arr _ (by decide)).trans hs,
      (hThroughSurplus.frame_arr _ (by decide)).trans hn,
      (hThroughSurplus.frame_arr _ (by decide)).trans hd⟩
  have hCountξ : ξ.vars "vec.n" = n :=
    (hThroughSurplus.frame_var _ (by decide)).trans hCount
  obtain ⟨τ, hTotal, hTotalValue, _⟩ :=
    (RecoveryVectorSumRAM.sumVector_spec (RationalColumnFill.rowSurplusRat Y)
      "fe.column.surplus" "fe.column.surplus.total" B
      hSurplusH hSurplus hnB hWidth.total
      (by
        intro s hs t ht
        simp at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      ξ ⟨hSurplusξ, hOnesξ, hCountξ⟩
  have hRun : Run B surplusTotalRAM σ τ (surplusTotalCost n H) := by
    simpa [surplusTotalRAM, surplusTotalCost, Nat.add_assoc] using
      hApply.seq (hZero.seq (hSurplusLoop.seq hTotal))
  refine ⟨τ, hRun, hTotalValue, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [Slice,
      hRun.frame_arr ("ell.shape" ++ ".s") (by decide),
      hRun.frame_arr ("ell.shape" ++ ".n") (by decide),
      hRun.frame_arr ("ell.shape" ++ ".d") (by decide)] using hMatrix i
  · rcases hOnesσ with ⟨hs, hn, hd⟩
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩
  · exact (hRun.frame_var "vec.n" (by decide)).trans hCount
  · exact (hRun.frame_var "fe.n" (by decide)).trans hnσ

end RecoverySurplusTotalRAM
end FairDivision.FE.Hardness
