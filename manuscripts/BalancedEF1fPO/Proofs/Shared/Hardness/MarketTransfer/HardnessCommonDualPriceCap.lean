import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonDualNormalized

/-!
# A price cap in the normalized common-improvement dual

The manuscript uses the smallest feasible nonnegative price of each good.
For unit-bounded values, this price is at most the largest welfare weight.
The existing normalized-dual theorem does not expose that last property, so
this module packages it with the same exact optimum and column normalization.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The same minimal-price proof with an explicit utility upper bound. -/
theorem minimalMatchingPrice_le_weightBound_of_upper {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℝ) (α ξ : Fin A → ℝ) (V m : ℝ)
    (hV : 0 ≤ V) (hw : ∀ i g, w i g ≤ V)
    (hα : ∀ i, 0 ≤ α i) (hξ : ∀ i, 0 ≤ ξ i)
    (hm : ∀ i, α i ≤ m) (g : Fin A) :
    minimalMatchingPrice hA w α ξ g ≤ V * m := by
  have hm0 : 0 ≤ m := (hα ⟨0, hA⟩).trans (hm ⟨0, hA⟩)
  unfold minimalMatchingPrice
  apply max_le (mul_nonneg hV hm0)
  apply Finset.sup'_le
  intro i _
  have hprod : α i * w i g ≤ V * α i := by
    nlinarith [mul_nonneg (hα i) (sub_nonneg.mpr (hw i g))]
  have hmax := mul_le_mul_of_nonneg_left (hm i) hV
  linarith [hprod, hξ i]

/-- Historical unit-range price bound, with the same statement. -/
theorem minimalMatchingPrice_le_weightBound {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℝ) (α ξ : Fin A → ℝ) (m : ℝ)
    (hw : ∀ i g, w i g ≤ 1)
    (hα : ∀ i, 0 ≤ α i) (hξ : ∀ i, 0 ≤ ξ i)
    (hm : ∀ i, α i ≤ m) (g : Fin A) :
    minimalMatchingPrice hA w α ξ g ≤ m := by
  simpa only [one_mul] using minimalMatchingPrice_le_weightBound_of_upper
    hA w α ξ 1 m (by norm_num) hw hα hξ hm g

/-- The normalized optimum can be chosen with each good price at most
every common upper bound on the welfare weights. This is the precise
minimal-price property needed to cap the source-market cutoff prices after
dividing by the largest expanded-market expenditure. -/
theorem exists_commonImprovementDual_normalized_priceBound_of_bddAbove {A : ℕ}
    (hA : 0 < A) (w x : Fin A → Fin A → ℝ)
    (V : ℝ) (hV : 0 ≤ V)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ V)
    (hx : IsMatchingFractional x)
    (hBounded : BddAbove {t : ℝ | FeasibleCommonGain w x t}) :
    ∃ α ξ p s : Fin A → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport w x α ξ p s ∧
      (∀ i, 0 ≤ s i) ∧
      (∑ i : Fin A, s i) = commonGainSup w x ∧
      (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
      (∀ g, (∀ i, w i g = 0) → p g = 0) ∧
      (∀ m, (∀ i, α i ≤ m) → ∀ g, p g ≤ V * m) := by
  obtain ⟨α, ξ, p, s, hα, hαsum, hξ, hp, hsupport,
      hsnonneg, hsum, _, _⟩ :=
    exists_commonImprovementDual_normalized_of_bddAbove hA w x
      (fun i g => (hw i g).1) hx hBounded
  let p' : Fin A → ℝ := minimalMatchingPrice hA w α ξ
  let s' : Fin A → ℝ := fun i =>
    ξ i + matchingSpending p' x i - α i * crossValue w x i i
  have hsupport' : IsMatchingPriceSupport w x α ξ p' s' :=
    minimalMatchingPrice_supportWitness hA w x α ξ
  have hprice : ∀ g, p' g ≤ p g :=
    fun g => minimalMatchingPrice_le hA w α ξ p hsupport.1 hp g
  have hslack : ∀ i, s' i ≤ s i := by
    intro i
    have hspend := matchingSpending_mono p' p x hx hprice i
    have hs := hsupport.2 i
    dsimp [s']
    linarith
  have hsumle : (∑ i : Fin A, s' i) ≤ commonGainSup w x := by
    calc
      (∑ i : Fin A, s' i) ≤ ∑ i : Fin A, s i := by
        apply Finset.sum_le_sum
        intro i _
        exact hslack i
      _ = commonGainSup w x := hsum
  have hsumge := commonGainSup_le_supportSlack_general hA w x hx
    α ξ p' s' hα hαsum hsupport'
  refine ⟨α, ξ, p', s', hα, hαsum, hξ,
    minimalMatchingPrice_nonneg hA w α ξ,
    hsupport', ?_, le_antisymm hsumle hsumge, ?_, ?_, ?_⟩
  · intro i
    exact matchingPriceSupport_slack_nonneg w x α ξ p' s' hx hsupport' i
  · intro g h hcols
    exact minimalMatchingPrice_identical hA w α ξ g h hcols
  · intro g hzero
    exact minimalMatchingPrice_zeroColumn hA w α ξ hξ g hzero
  · intro m hm g
    exact minimalMatchingPrice_le_weightBound_of_upper hA w α ξ V m hV
      (fun i g => (hw i g).2) hα hξ hm g

/-- Historical unit-range API, sharing the same capped normalization proof. -/
theorem exists_commonImprovementDual_normalized_priceBound {A : ℕ}
    (hA : 0 < A) (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x) :
    ∃ α ξ p s : Fin A → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport w x α ξ p s ∧
      (∀ i, 0 ≤ s i) ∧
      (∑ i : Fin A, s i) = commonGainSup w x ∧
      (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
      (∀ g, (∀ i, w i g = 0) → p g = 0) ∧
      (∀ m, (∀ i, α i ≤ m) → ∀ g, p g ≤ m) := by
  simpa only [one_mul] using
    exists_commonImprovementDual_normalized_priceBound_of_bddAbove hA w x 1
      (by norm_num) hw hx (feasibleCommonGain_bddAbove hA w x hw hx)

end FairDivision.FE.Hardness
