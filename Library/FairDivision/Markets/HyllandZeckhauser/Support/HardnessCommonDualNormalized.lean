import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonDualExistence

/-!
# Normalized common-improvement supporting prices

This is the mathematical assertion of the manuscript's
`lem:common-improvement-dual`: nonnegative normalized welfare weights,
nonnegative potentials and prices, exact total slack, equal prices on
identical columns, and zero price on globally zero columns. The separate
computational assertion that rational linear programs find these values
with polynomial bit complexity is not claimed here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Decreasing nonnegative item prices decreases a feasible row's spending. -/
theorem matchingSpending_mono {A : ℕ}
    (p q : Fin A → ℝ) (x : Fin A → Fin A → ℝ)
    (hx : IsMatchingFractional x) (hpq : ∀ g, p g ≤ q g)
    (i : Fin A) :
    matchingSpending p x i ≤ matchingSpending q x i := by
  unfold matchingSpending
  apply Finset.sum_le_sum
  intro g _
  exact mul_le_mul_of_nonneg_left (hpq g) (hx.1 i g)

/-- The paper's common-improvement dual witness, with its exact
identical-column and zero-column price normalizations. -/
theorem exists_commonImprovementDual_normalized_of_bddAbove {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g)
    (hx : IsMatchingFractional x)
    (hBounded : BddAbove {t : ℝ | FeasibleCommonGain w x t}) :
    ∃ α ξ p s : Fin A → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport w x α ξ p s ∧
      (∀ i, 0 ≤ s i) ∧
      (∑ i : Fin A, s i) = commonGainSup w x ∧
      (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
      (∀ g, (∀ i, w i g = 0) → p g = 0) := by
  obtain ⟨α, ξ, p, s, hα, hαsum, hξ, hp, hsupport, hsum⟩ :=
    exists_commonImprovementDual_of_bddAbove hA w x hw hx hBounded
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
    hsupport', ?_, le_antisymm hsumle hsumge, ?_, ?_⟩
  · intro i
    exact matchingPriceSupport_slack_nonneg w x α ξ p' s' hx hsupport' i
  · intro g h hcols
    exact minimalMatchingPrice_identical hA w α ξ g h hcols
  · intro g hzero
    exact minimalMatchingPrice_zeroColumn hA w α ξ hξ g hzero

/-- Historical unit-bound API, reusing the exact normalized dual proof. -/
theorem exists_commonImprovementDual_normalized {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x) :
    ∃ α ξ p s : Fin A → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport w x α ξ p s ∧
      (∀ i, 0 ≤ s i) ∧
      (∑ i : Fin A, s i) = commonGainSup w x ∧
      (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
      (∀ g, (∀ i, w i g = 0) → p g = 0)  := by
  exact exists_commonImprovementDual_normalized_of_bddAbove hA w x
    (fun i g => (hw i g).1) hx (feasibleCommonGain_bddAbove hA w x hw hx)

end FairDivision.FE.Hardness
