import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetMatrixForm
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Canonical all-ones vector for recovery sums

The existing bounded constant-fill command initializes all three
fields of the reusable rational ones vector.  Matrix-vector products
and dot products then perform all row sums and total sums.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryOnesRAM

open RecoveryBudgetMatrixForm
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamZeroArray

/-- Canonical sign/numerator/denominator fields for rational one. -/
def initializeOnes : Com :=
  .seq (fillConstant "fe.recovery.ones.s" 0)
    (.seq (fillConstant "fe.recovery.ones.n" 1)
      (fillConstant "fe.recovery.ones.d" 1))

theorem initializeOnes_spec (n B : ℕ)
    (hB : 1 < B) (hnB : n < B) :
    Spec B
      (fun σ => (σ.arrs "fe.recovery.ones.s").length = n ∧
        (σ.arrs "fe.recovery.ones.n").length = n ∧
        (σ.arrs "fe.recovery.ones.d").length = n ∧
        σ.vars "vec.n" = n)
      initializeOnes
      (fun _ τ => Represents "fe.recovery.ones" (List.ofFn (ones n)) τ ∧
        τ.vars "vec.n" = n)
      (33 * n + 18) := by
  intro σ ⟨hs, hn, hd, hCount⟩
  obtain ⟨υ, hSign, hSignArray, hCountυ, hFrameSign⟩ :=
    (fillConstant_spec B n 0 "fe.recovery.ones.s" hnB (by omega))
      σ ⟨hs, hCount⟩
  obtain ⟨θ, hNum, hNumArray, hCountθ, hFrameNum⟩ :=
    (fillConstant_spec B n 1 "fe.recovery.ones.n" hnB hB)
      υ ⟨by rw [hFrameSign _ (by decide)]; exact hn, hCountυ⟩
  obtain ⟨τ, hDen, hDenArray, hCountτ, hFrameDen⟩ :=
    (fillConstant_spec B n 1 "fe.recovery.ones.d" hnB hB)
      θ ⟨by rw [hFrameNum _ (by decide), hFrameSign _ (by decide)]; exact hd,
        hCountθ⟩
  have hSignτ : τ.arrs "fe.recovery.ones.s" = List.replicate n 0 := by
    rw [hFrameDen _ (by decide), hFrameNum _ (by decide), hSignArray]
  have hNumτ : τ.arrs "fe.recovery.ones.n" = List.replicate n 1 := by
    rw [hFrameDen _ (by decide), hNumArray]
  refine ⟨τ, ?_, ?_, hCountτ⟩
  · have hCost : (11 * n + 6) + ((11 * n + 6) + (11 * n + 6)) = 33 * n + 18 := by omega
    simpa only [initializeOnes, hCost] using hSign.seq (hNum.seq hDen)
  · have listed (f : ℚ → ℕ) : List.ofFn (f ∘ ones n) = List.replicate n (f 1) :=
      List.ofFn_const n (f 1)
    simpa only [Represents, String.reduceAppend, List.map_ofFn, listed] using
      (show τ.arrs "fe.recovery.ones.s" = List.replicate n (rationalSign 1) ∧
        τ.arrs "fe.recovery.ones.n" = List.replicate n ((1 : ℚ).num.natAbs) ∧
        τ.arrs "fe.recovery.ones.d" = List.replicate n ((1 : ℚ).den) from
        ⟨hSignτ, hNumτ, hDenArray⟩)

end RecoveryOnesRAM
end FairDivision.FE.Hardness
