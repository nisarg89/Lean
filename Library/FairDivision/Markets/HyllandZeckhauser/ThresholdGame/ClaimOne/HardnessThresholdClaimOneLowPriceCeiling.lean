import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorCommonDualBounds
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorLowExpenditure

/-!
# Claim 1 low-good price ceiling from the actual floor market

The near-switch branch follows from the reference window. Above the
switch, the common optimal floor demand dual has `β≥1/4`, and the
population slack estimate bounds total low expenditure by one. The
remaining smallness row is the explicit market-wide `ε` hierarchy.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Claim 1's coarse low-group ceiling, with the common demand dual and
the two switch cases discharged from the actual restricted-HZ market. -/
theorem floorBuyerFin_lowPrice_le_elevenTenths_of_HZ
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q r : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hsmall : ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ 1 / 640)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG
      (s.lowGoodSet G v), p g = q) :
    q ≤ 11 / 10 := by
  have hwindow := s.floorReferencePrice_window_of_uniform
    G hG v ε r hε hεhi x p hHZ hpriceR
  by_cases hnear : q ≤ r / 2 + 1 / 20
  · exact floorLowPrice_le_elevenTenths_of_nearSwitch
      r q (1 / 20) hwindow.2 (by norm_num) hnear
  · obtain ⟨β, μ, hdual, hβ, _⟩ :=
      s.exists_floorBuyerFin_commonDual_beta_mu_bounds
        G hG v ε r hε hεhi x p hHZ hpriceR
    have hswitch : r / 2 + 1 / 20 ≤ q := by linarith
    have hsmall' :
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤
          (1 / 20 : ℝ) / 32 := by linarith [hsmall]
    have hsmall'' :
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤
          1 / 16 := by linarith [hsmall]
    exact s.lowGoodPrice_le_elevenTenths_of_floorDual
      G hG v ε q r β μ (1 / 20)
      hε hεhi hβ (by norm_num) hsmall' hsmall''
      x p hHZ hpriceR hpriceL hdual hswitch

end ThresholdMarketScale
end FairDivision.FE.Hardness
