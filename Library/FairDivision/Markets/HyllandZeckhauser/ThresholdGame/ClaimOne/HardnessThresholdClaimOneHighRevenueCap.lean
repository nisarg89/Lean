import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneThreeGroupBudget

/-!
# Claim 1 selected high expenditure is at most high-good revenue

This is unit-column clearing plus nonnegative purchases. It does not need a
classification of the other purchasers or a price bound outside the high
group. In the actual threshold market the high group has thirty-two goods.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Any selected buyers' expenditure on a set of goods is at most those
goods' total unit-supply revenue. -/
theorem hzSelectedGroupExpenditure_le_groupRevenue {A : ℕ}
    (x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ g, 0 ≤ p g)
    (I H : Finset (Fin A)) :
    (∑ i ∈ I, ∑ g ∈ H, p g * x i g) ≤ ∑ g ∈ H, p g := by
  classical
  calc
    (∑ i ∈ I, ∑ g ∈ H, p g * x i g) =
        ∑ g ∈ H, ∑ i ∈ I, p g * x i g := by rw [Finset.sum_comm]
    _ ≤ ∑ g ∈ H, ∑ i : Fin A, p g * x i g := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ I
      · intro i _ _
        exact mul_nonneg (hp g) (hx.1 i g)
    _ = ∑ g ∈ H, p g := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.mul_sum, hx.2.2 g, mul_one]

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual upper buyers cannot spend more than `32P` on high goods. -/
theorem upperBuyerFin_highExpenditure_le_thirtyTwoPrice
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG
      (s.highGoodSet G v), p g = P) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
        p g * x i g) ≤ (s.highGoods : ℝ) * P := by
  let H := s.goodSetFin G hG (s.highGoodSet G v)
  have hraw := hzSelectedGroupExpenditure_le_groupRevenue
    x p hHZ.1 hHZ.2.1
    (s.buyerSetFin G (s.upperBuyerSet G v)) H
  have hcard : H.card = s.highGoods := by
    dsimp only [H]
    rw [s.goodSetFin_card G hG, s.highGoodSet_card G v]
  have hsum : (∑ g ∈ H, p g) = (H.card : ℝ) * P := by
    calc
      (∑ g ∈ H, p g) = ∑ _g ∈ H, P := by
        apply Finset.sum_congr rfl
        intro g hg
        exact hpriceH g hg
      _ = (H.card : ℝ) * P := by
        simp only [Finset.sum_const, nsmul_eq_mul]
  dsimp only [H] at hraw ⊢
  rw [hcard] at hsum
  exact hraw.trans hsum.le

end ThresholdMarketScale
end FairDivision.FE.Hardness
