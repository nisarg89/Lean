import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorAverageNumerics
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceWindow

/-!
# Reference window and floor-target lower sides of Claim 1

This composes the actual restricted-HZ reference-price window with the named
floor-buyer average and demand-dual estimates. It obtains the lower sides of
the low and middle target-price intervals, with explicit error coefficients.
The upper sides of those intervals and the high-group price comparisons are
separate Claim 1 obligations. No polynomial-time claim is made here.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The reference price and both floor-target lower bounds follow from the
actual restricted-HZ answer with the manuscript's concrete market scale.
The only numerical error premise is `0 ≤ ε ≤ 1/100`. -/
theorem floorBuyerFin_referenceWindow_and_targetLower_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (ε r : ℝ) (hεlo : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r) :
    (19 / 10 : ℝ) ≤ r ∧ r ≤ 21 / 10 ∧
      r / 2 - 56 * ε ≤ p gL ∧ r - 64 * ε ≤ p gM := by
  obtain ⟨gR, hgR⟩ := s.floorBuyerFin_reference_nonempty G hG v
  obtain ⟨hrlo, hrhi⟩ :=
    s.floorReferencePrice_window_of_uniform G hG v ε r
      hεlo hεhi x p hHZ hpriceR
  obtain ⟨hL, hM⟩ :=
    s.floorBuyerFin_targetPrice_of_restrictedHZ_window G hG v
      i gL gM gR hi hgL hgM hgR ε r (p gL) (p gM)
      hεlo hεhi hrlo hrhi x p hHZ hpriceR rfl rfl
  exact ⟨hrlo, hrhi, hL, hM⟩

/-- The same bounds for the equalized price vector used by the finite HZ
market decoder. The lower bounds apply to its low and middle prices. -/
theorem floorBuyerFin_groupReferenceWindow_and_targetLower
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (ε : ℝ) (hεlo : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∃ r : ℝ,
      (∀ g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v),
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = r) ∧
      (19 / 10 : ℝ) ≤ r ∧ r ≤ 21 / 10 ∧
      r / 2 - 56 * ε ≤
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p gL ∧
      r - 64 * ε ≤
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p gM := by
  let q := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  have hHZq : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x q :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ
  obtain ⟨r, hpriceR⟩ := s.floorReferenceGroup_minPrice_uniform G hG v p
  have hmain := s.floorBuyerFin_referenceWindow_and_targetLower_of_uniform
    G hG v i gL gM hi hgL hgM ε r hεlo hεhi
    x q hHZq hpriceR
  exact ⟨r, hpriceR, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
