import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZLowerDearLowDualOptimal
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowerNearBudget
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketZeroGood
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZZeroGood

/-!
# Common lower-link demand dual in the dear-low branch

The balancing good is free and zero-valued. It fills the explicit
middle-good purchase of every identical lower-link buyer, producing
the common optimal dual `(1/m,0)` with slope at least one fifth.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem lowerBuyerFin_commonDearLowDual
    (hG : G.IsAdmissible) (v : Fin n)
    (gM : Fin (s.marketSize G))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (ε q m : ℝ)
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hdear : m / 2 ≤ q)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m) :
    (1 / 5 : ℝ) ≤ 1 / m ∧
      ∀ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
        IsHZDemandDualOptimal (s.marketValueFin G hG i) p (1 / m) 0 := by
  obtain ⟨g₀, hzero⟩ := s.exists_marketValueFin_zero_good G hG
  have hp₀ : p g₀ = 0 :=
    restrictedHZ_zeroColumn_price_zero ε
      (s.marketValueFin G hG) x p hHZ g₀ hzero
  have hm0 : 0 < m := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hβ : (1 / 5 : ℝ) ≤ 1 / m := by
    apply (le_div_iff₀ hm0).2
    linarith
  refine ⟨hβ, ?_⟩
  intro i hi
  exact hzLowerDearLowDual_optimal (s.marketValueFin G hG i) p
    (s.goodSetFin G hG (s.lowGoodSet G v))
    (s.goodSetFin G hG (s.middleGoodSet G v))
    gM g₀ hgM q m hm1 hdear hHZ.2.1 hpriceL hpriceM
    hp₀ (hzero i)
    (fun g => s.lowerBuyerFin_value_eq_twoGroups G hG v i g hi)
    (s.lowGoodSetFin_disjoint_middleGoodSetFin G hG v)

end ThresholdMarketScale
end FairDivision.FE.Hardness
