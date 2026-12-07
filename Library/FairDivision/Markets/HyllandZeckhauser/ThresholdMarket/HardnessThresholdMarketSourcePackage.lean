import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassCoverage
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketZeroGood
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketGroupPrice
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZZeroGood

/-!
# Source promises and restricted HZ data for the threshold market

The four source-class cases prove a property of the utility table. They do
not construct an equilibrium or decode one. This module packages the exact
market promises and records, as a separate implication, what an assumed
restricted approximate HZ answer supplies after groupwise price reduction.
The local price-to-threshold decoder remains a separate mathematical theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The explicit square threshold market has every source-class promise,
unit-interval utilities, and an actual globally zero-valued good. -/
theorem marketValueFin_sourcePromises (hG : G.IsAdmissible) :
    SourceClassCovered (s.marketValueFin G hG) ∧
      (∀ i g, 0 ≤ s.marketValueFin G hG i g ∧
        s.marketValueFin G hG i g ≤ 1) ∧
      ∃ g : Fin (s.marketSize G),
        ∀ i, s.marketValueFin G hG i g = 0 := by
  refine ⟨s.marketValueFin_sourceClassCovered G hG, ?_,
    s.exists_marketValueFin_zero_good G hG⟩
  intro i g
  exact s.marketValueFin_unit_interval G hG i g

/-- If a restricted approximate HZ answer is supplied, lowering prices
within equal-utility good groups preserves that full relation. The globally
zero-valued balancing good has zero reduced price. The utility-row class
coverage is independent of this assumed answer. -/
theorem restrictedHZ_sourcePackage (hG : G.IsAdmissible)
    (ζ : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ζ (s.marketValueFin G hG) x p) :
    SourceClassCovered (s.marketValueFin G hG) ∧
      (∀ i g, 0 ≤ s.marketValueFin G hG i g ∧
        s.marketValueFin G hG i g ≤ 1) ∧
      ∃ g₀ : Fin (s.marketSize G),
        (∀ i, s.marketValueFin G hG i g₀ = 0) ∧
        IsRestrictedApproxHZ ζ (s.marketValueFin G hG) x
          (hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p) ∧
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g₀ = 0 := by
  obtain ⟨hclass, hunit, g₀, hzero⟩ :=
    s.marketValueFin_sourcePromises G hG
  have hHZ' := s.restrictedHZ_of_marketGroupMinimumPrice G hG ζ x p hHZ
  refine ⟨hclass, hunit, g₀, hzero, hHZ', ?_⟩
  exact restrictedHZ_zeroColumn_price_zero ζ
    (s.marketValueFin G hG) x
    (hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p)
    hHZ' g₀ hzero

end ThresholdMarketScale
end FairDivision.FE.Hardness
