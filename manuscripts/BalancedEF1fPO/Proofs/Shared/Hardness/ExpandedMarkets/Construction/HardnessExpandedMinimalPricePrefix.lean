import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMinimalPrice
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreCompareRAM
import ArithmeticPrograms.Rational.RationalMaximumPrefix
import Mathlib.Tactic

/-!
# Prefix maximum for the manuscript's minimal supporting price

The price scan starts at zero and visits agents in physical order.
The shared adapter to Mathlib's finite maximum fold supplies the loop
identities and rational-height bound. Its final value is exactly the
manuscript's nonnegative supporting price.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MinimalPricePrefix

open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

def value {A : ℕ} (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (g : Fin A) (k : ℕ) : ℚ :=
  RationalMaximumPrefix.value (fun i => α i * w i g - ξ i) k

@[simp] theorem zero {A : ℕ} (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (g : Fin A) : value w α ξ g 0 = 0 := by
  simp [value]

theorem succ {A : ℕ} (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (g : Fin A) (k : ℕ) (hk : k < A) :
    value w α ξ g (k + 1) =
      max (value w α ξ g k) (α ⟨k, hk⟩ * w ⟨k, hk⟩ g - ξ ⟨k, hk⟩) := by
  exact RationalMaximumPrefix.succ _ k hk

/-- The loop's fold and the paper's nonempty supremum have equal values. -/
theorem done {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℚ) (α ξ : Fin A → ℚ) (g : Fin A) :
    value w α ξ g A = RationalCommonLP.minimalPriceRat hA w α ξ g := by
  simpa [value, RationalCommonLP.minimalPriceRat] using
    RationalMaximumPrefix.done hA (fun i => α i * w i g - ξ i)

theorem height {A H : ℕ} (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (g : Fin A) (k : ℕ)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hα : ∀ i, Height (α i) H) (hξ : ∀ i, Height (ξ i) H) :
    Height (value w α ξ g k) (2 * H ^ 3) := by
  apply RationalMaximumPrefix.height _ k (by
    have hHpos : 0 < H := by omega
    have hcap : 0 < 2 * H ^ 3 := by positivity
    omega)
  intro i
  simpa [FairDivision.FE.comparisonFaceAdjustedScore] using
    FairDivision.FE.comparisonFaceAdjustedScore_height
      w α ξ g i H (hw i g) (hα i) (hξ i)

end MinimalPricePrefix
end FairDivision.FE.Hardness
