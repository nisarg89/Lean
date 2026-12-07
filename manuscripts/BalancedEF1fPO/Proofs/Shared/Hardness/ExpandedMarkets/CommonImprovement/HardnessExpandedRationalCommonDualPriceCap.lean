import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDualReal
import Mathlib.Tactic

/-!
# Rational minimal-price cap

The paper's minimum supporting price is rational when its dual is
rational.  Unit-bounded item values cap this price by any common bound
on the rational welfare weights.  This is the property used after
rescaling expanded-market expenditure.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

/-- Rational minimal prices never exceed a common upper bound on the
welfare weights in a unit-bounded market. -/
theorem minimalPriceRat_le_weightBound {A : ℕ}
    (hA : 0 < A)
    (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (m : ℚ)
    (hw : ∀ i g, w i g ≤ 1)
    (hα : ∀ i, 0 ≤ α i)
    (hξ : ∀ i, 0 ≤ ξ i)
    (hm : ∀ i, α i ≤ m) (g : Fin A) :
    minimalPriceRat hA w α ξ g ≤ m := by
  have hm0 : 0 ≤ m := (hα ⟨0, hA⟩).trans (hm ⟨0, hA⟩)
  unfold minimalPriceRat
  apply max_le hm0
  apply Finset.sup'_le
  intro i _
  have hprod : α i * w i g ≤ α i := by
    nlinarith [mul_nonneg (hα i) (sub_nonneg.mpr (hw i g))]
  linarith [hprod, hξ i, hm i]

/-- The actual exact solver reply admits the same quantitative
minimal-price bound as the manuscript's real dual. -/
theorem exists_rational_commonDual_withPriceCap {A : ℕ}
    (hA : 0 < A)
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g,
      0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional
      (fun i g => (x i g : ℝ))) :
    ∃ α ξ p s : Fin A → ℚ,
      (∀ i, 0 ≤ α i) ∧
      (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧
      (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport
        (fun i g => (w i g : ℝ))
        (fun i g => (x i g : ℝ))
        (fun i => (α i : ℝ))
        (fun i => (ξ i : ℝ))
        (fun g => (p g : ℝ))
        (fun i => (s i : ℝ)) ∧
      (∀ i, 0 ≤ s i) ∧
      ((∑ i : Fin A, s i : ℚ) : ℝ) =
        commonGainSup
          (fun i g => (w i g : ℝ))
          (fun i g => (x i g : ℝ)) ∧
      (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
      (∀ g, (∀ i, w i g = 0) → p g = 0) ∧
      (∀ m : ℚ, (∀ i, α i ≤ m) → ∀ g, p g ≤ m) := by
  obtain ⟨α, ξ, p, s, hα, hαsum, hξ, hp,
    hsupport, hsnonneg, hsum, hidentical, hzero,
    hpdef⟩ :=
    exists_rational_commonDual_realCertificate hA w x hw hx
  refine ⟨α, ξ, p, s, hα, hαsum, hξ, hp,
    hsupport, hsnonneg, hsum, hidentical, hzero, ?_⟩
  intro m hm g
  rw [hpdef]
  exact minimalPriceRat_le_weightBound hA w α ξ m
    (fun i h => by exact_mod_cast (hw i h).2)
    hα hξ hm g

end RationalCommonLP
end FairDivision.FE.Hardness
