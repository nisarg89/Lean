import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorAverageNumerics
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceWindow

/-!
# Claim 1 common floor demand dual with quantitative bounds

The zero-price balancing good supplies an attained dual common to all
floor buyers. Population averaging and the nominal reference window
bound its mass multiplier and force the budget multiplier above `1/4`.
This is the dual input of the low-expenditure branch of Claim 1.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual restricted-HZ floor population has one common optimal
budget/mass dual with the explicit Claim 1 bounds. -/
theorem exists_floorBuyerFin_commonDual_beta_mu_bounds
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r) :
    ∃ β μ : ℝ,
      (∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) ∧
      1 / 4 ≤ β ∧ μ ≤ 12 * ε := by
  obtain ⟨β, μ, hdual⟩ :=
    s.exists_floorBuyerFin_commonDemandDual G hG v ε x p hHZ
  have hwindow := s.floorReferencePrice_window_of_uniform
    G hG v ε r hε hεhi x p hHZ hpriceR
  have hmargins := floorAverage_margins_of_referenceWindow
    ε r hε hεhi hwindow.1 hwindow.2
  obtain ⟨_, _, hμ, _⟩ := s.floorBuyerFin_averageDualErrors
    G hG v ε r hε (by linarith [hwindow.1])
    x p hHZ hpriceR β μ hdual hmargins.1 hmargins.2
  obtain ⟨i, hi⟩ := s.floorBuyerFin_population_nonempty G hG v
  obtain ⟨gR, hgR⟩ := s.floorBuyerFin_reference_nonempty G hG v
  have hbR : (1 / 4 : ℝ) * (21 / 10) ≤ 1 - 12 * ε := by
    nlinarith [hεhi]
  have hβ := s.floorBuyerFin_betaLower_of_referenceCap
    G hG v i gR hi hgR p r β μ
    (1 / 4) (21 / 10) (12 * ε)
    (hpriceR gR hgR) (hdual i hi)
    hwindow.2 (by norm_num) hμ hbR
  exact ⟨β, μ, hdual, hβ, hμ⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
