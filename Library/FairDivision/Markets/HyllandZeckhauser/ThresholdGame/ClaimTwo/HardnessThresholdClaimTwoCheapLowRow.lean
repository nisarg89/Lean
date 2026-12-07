import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoCheapLowScalar
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowerNearBudget
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZFloorAverageCore

/-!
# A named lower-link row in the cheap-low branch

This transports the manuscript's mixed-demand arithmetic to a literal
lower-link buyer. Low and middle goods are the only valued groups; the
complement has zero value. A positive dual mass multiplier charges that
complement, while matching mass and row budget bound middle payment.

The optimal mixed dual itself is supplied as an explicit hypothesis here;
its construction from the `q<1<m` two-good demand will be a separate
market lemma.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Rowwise middle-payment estimate for an actual lower-link buyer.
The equation `μ(m−q)=Δ` is exactly the mixed-demand dual identity. -/
theorem lowerBuyerFin_middlePayment_gap_bound
    (hG : G.IsAdmissible) (v : Fin n)
    (i : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.lowerBuyerSet G v))
    (ε q m δ Δ β μ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΔ : 0 < Δ)
    (hq : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - δ - 59 * ε ≤ q)
    (hgap : q ≤ m / 2)
    (hD : 0 < m - q) (hDhi : m - q ≤ 3)
    (hμD : μ * (m - q) = Δ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hdual : IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) :
    Δ * (∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g * x i g) ≤
      2 * Δ * (δ + 60 * ε) + (66 / 5) * ε := by
  classical
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  let Z := (Finset.univ : Finset (Fin (s.marketSize G))) \ (L ∪ M)
  let l : ℝ := bundleMass x L i
  let mMass : ℝ := bundleMass x M i
  let z : ℝ := bundleMass x Z i
  have hβ : 0 ≤ β := hdual.1
  have hμ : 0 ≤ μ := hdual.2.2.1
  have hzero (g : Fin (s.marketSize G)) (hg : g ∈ Z) :
      s.marketValueFin G hG i g = 0 := by
    have hout := (Finset.mem_sdiff.mp hg).2
    have hgL : g ∉ L := fun h => hout (Finset.mem_union.mpr (Or.inl h))
    have hgM : g ∉ M := fun h => hout (Finset.mem_union.mpr (Or.inr h))
    rw [s.lowerBuyerFin_value_eq_twoGroups G hG v i g hi]
    simp [L, M, hgL, hgM]
  have hzeroCharge : μ * z ≤ 2 * ε := by
    dsimp [z]
    apply hzSelectedMass_mul_slack_le_twoError
      ε μ hε (s.marketValueFin G hG) x p hHZ i β μ hdual Z
    intro g hg
    rw [hzero g hg]
    have hp := hHZ.2.1 g
    nlinarith [mul_nonneg hβ hp]
  have hzNonneg : 0 ≤ z := by
    dsimp [z, bundleMass]
    apply Finset.sum_nonneg
    intro g _
    exact hHZ.1.1 i g
  have hzeroGap : Δ * z ≤ 6 * ε :=
    hzLowerMixedZeroMass_gap_charge ε Δ (m - q) μ z
      hΔ hD hDhi hμD hzNonneg hzeroCharge
  have hmiddleNonneg : 0 ≤ mMass := by
    dsimp [mMass, bundleMass]
    apply Finset.sum_nonneg
    intro g _
    exact hHZ.1.1 i g
  have hcover : 1 ≤ l + mMass + z := by
    have h := hzComplementMass_cover x hHZ.1 L M i
    dsimp [l, mMass, z, Z]
    linarith
  have hdisj : Disjoint L M :=
    s.lowGoodSetFin_disjoint_middleGoodSetFin G hG v
  have hselected :
      (∑ g ∈ L ∪ M, x i g * p g) ≤ matchingSpending p x i := by
    calc
      (∑ g ∈ L ∪ M, x i g * p g) ≤
          ∑ g : Fin (s.marketSize G), x i g * p g := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.subset_univ (L ∪ M)
            · intro g _ _
              exact mul_nonneg (hHZ.1.1 i g) (hHZ.2.1 g)
      _ = matchingSpending p x i := rfl
  have hbudget : q * l + m * mMass ≤ 1 + ε := by
    have hrow := hHZ.2.2.2.1 i
    rw [Finset.sum_union hdisj] at hselected
    have hLpay : (∑ g ∈ L, x i g * p g) = q * l := by
      dsimp [l, bundleMass]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [hpriceL g (by simpa only [L] using hg)]
      ring
    have hMpay : (∑ g ∈ M, x i g * p g) = m * mMass := by
      dsimp [mMass, bundleMass]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [hpriceM g (by simpa only [M] using hg)]
      ring
    rw [hLpay, hMpay] at hselected
    linarith
  have hscalar := hzLowerMiddlePayment_quantitative_cover
    ε q m l mMass z δ Δ hε hδ hΔ hmiddleNonneg hzNonneg
    hq hqhi hqlower hgap hcover hbudget hzeroGap
  have hpay :
      (∑ g ∈ M, p g * x i g) = m * mMass := by
    dsimp [mMass, bundleMass]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [hpriceM g (by simpa only [M] using hg)]
  change Δ * (∑ g ∈ M, p g * x i g) ≤ _
  rw [hpay]
  exact hscalar

end ThresholdMarketScale
end FairDivision.FE.Hardness
