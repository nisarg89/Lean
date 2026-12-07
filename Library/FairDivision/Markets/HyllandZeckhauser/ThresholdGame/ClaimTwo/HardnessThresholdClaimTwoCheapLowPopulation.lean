import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoCheapLowRow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowGapBudgets

/-!
# Aggregate lower-link middle payment in the cheap-low branch

The mixed-dual row estimate is summed over the actual named lower-link
population. The count `≤257`, the manuscript's `δ=3/(16k)`, and the
comparison tolerance absorb every approximation term.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem sourceDelta_le_oneThousandth :
    (3 : ℝ) / (16 * (s.k : ℝ)) ≤ 1 / 1000 := by
  have hk : (28032 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast s.k_lower
  have hk0 : (0 : ℝ) < (s.k : ℝ) := by linarith
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (s.k : ℝ))).2
  nlinarith

/-- Conditional on the lower-link common optimal mixed dual, the named
population spends at most one on middle goods in the cheap-low branch. -/
theorem lowerBuyerFin_middleExpenditure_le_one_of_cheapLow
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q m Δ β μ : ℝ)
    (hε : 0 ≤ ε) (hΔ : 0 < Δ)
    (hscaled : (s.k : ℝ) * ε ≤ 1 / 1000000)
    (hgapCmp :
      ((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε ≤ Δ)
    (hq : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - 3 / (16 * (s.k : ℝ)) - 59 * ε ≤ q)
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
    (hdual : ∀ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) :
    (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
        p g * x i g) ≤ 1 := by
  classical
  let I := s.buyerSetFin G (s.lowerBuyerSet G v)
  let δ : ℝ := 3 / (16 * (s.k : ℝ))
  let E : Fin (s.marketSize G) → ℝ := fun i =>
    ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g
  have hC : I.card ≤ 257 := by
    dsimp [I]
    rw [s.buyerSetFin_card G, s.lowerBuyerSet_card G v]
    unfold lowerLinks
    omega
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hδhi : δ ≤ 1 / 1000 := s.sourceDelta_le_oneThousandth
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hεtiny : ε ≤ 1 / 1000000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hε]
  have href : (0 : ℝ) ≤ ((s.referenceTolerance : ℚ) : ℝ) := by
    exact_mod_cast (s.floor_referenceTolerance_window).1
  have hgap9000 : 9000 * ε ≤ Δ := by
    have hεk : ε ≤ (s.k : ℝ) * ε := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) hε]
    nlinarith [hgapCmp, hεk, href]
  have hrow : ∀ i ∈ I,
      Δ * E i ≤ 2 * Δ * (δ + 60 * ε) + (66 / 5) * ε := by
    intro i hi
    exact s.lowerBuyerFin_middlePayment_gap_bound G hG v i hi
      ε q m δ Δ β μ hε hδ0 hΔ hq hqhi
      (by simpa only [δ] using hqlower)
      hgap hD hDhi hμD x p hHZ hpriceL hpriceM (hdual i hi)
  exact hzClaimTwo_cheapLow_lowerMiddlePayment_le_one
    I ε δ Δ E hε hδ0 hΔ hC hδhi hεtiny hgap9000 hrow

end ThresholdMarketScale
end FairDivision.FE.Hardness
