import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorTargetPrice
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZFloorAverageCore
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassBounds

/-!
# Actual threshold-market floor rows in the Claim 1 average

These lemmas connect the generic finite average to the named
floor buyers, low/middle goods, floor-reference goods, and balancing goods
of the manuscript's square market. No endpoint in this file asserts the
still-open quantitative reference interval or demand-dual existence.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual floor buyer's utility is bounded pointwise by the
indicators of her own reference and low/middle target groups. -/
theorem floorBuyerFin_value_le_reference_targetIndicators
    (hG : G.IsAdmissible) (v : Fin n)
    (i : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (g : Fin (s.marketSize G)) :
    s.marketValueFin G hG i g ≤
      (if g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v)
        then (1 : ℝ) else 0) +
      (if g ∈ s.goodSetFin G hG (s.lowMiddleGoodSet G v)
        then (1 : ℝ) else 0) := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.floorBuyerSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hu := s.floorUtility_le_namedIndicators G v a
    ((s.goodEquivFin G hG).symm g)
  have huR :
      ((s.marketUtility G
        (⟨v, .inr (.inr (.inl a))⟩ : s.ListedBuyer G)
        ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) ≤
      (if (s.goodEquivFin G hG).symm g ∈
        s.floorReferenceGoodSet G v then (1 : ℝ) else 0) +
      (if (s.goodEquivFin G hG).symm g ∈
        s.lowMiddleGoodSet G v then (1 : ℝ) else 0) := by
    exact_mod_cast hu
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) ≤
      (if g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v)
        then (1 : ℝ) else 0) +
      (if g ∈ s.goodSetFin G hG (s.lowMiddleGoodSet G v)
        then (1 : ℝ) else 0)
  rw [← ha]
  simpa only [s.mem_goodSetFin_iff G hG
    (s.floorReferenceGoodSet G v) g,
    s.mem_goodSetFin_iff G hG (s.lowMiddleGoodSet G v) g] using huR

/-- Outside her three approved groups, the named floor buyer values a
good at zero. This includes the added balancing goods. -/
theorem floorBuyerFin_zero_outsideReferenceTargets
    (hG : G.IsAdmissible) (v : Fin n)
    (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgR : g ∉ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (hgT : g ∉ s.goodSetFin G hG (s.lowMiddleGoodSet G v)) :
    s.marketValueFin G hG i g = 0 := by
  have hub := s.floorBuyerFin_value_le_reference_targetIndicators
    G hG v i hi g
  simp only [if_neg hgR, if_neg hgT, zero_add] at hub
  rcases s.marketValueFin_threeValues G hG i g with hz | hh | ho
  · exact hz
  · norm_num [hh] at hub
  · norm_num [ho] at hub

/-- The manuscript's `θ=1/4` supply inequality, transported to the
actual square-Fin low/middle and floor-buyer sets. -/
theorem floorBuyerFin_targetSupply_quarter
    (hG : G.IsAdmissible) (v : Fin n) :
    ((s.goodSetFin G hG (s.lowMiddleGoodSet G v)).card : ℝ) ≤
      ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) / 4 := by
  have ho := (hG.2.2 v).1
  have hnat := s.four_targetSupply_lt_floorBuyers
    (G.outNeighbors v).card ho
  have hreal : (4 : ℝ) *
      ((s.goodSetFin G hG (s.lowMiddleGoodSet G v)).card : ℝ) <
      ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) := by
    rw [s.goodSetFin_card G hG (s.lowMiddleGoodSet G v),
      s.buyerSetFin_card G (s.floorBuyerSet G v),
      s.lowMiddleGoodSet_card G v, s.floorBuyerSet_card G v]
    exact_mod_cast hnat
  linarith

/-- Both named populations needed by the average are nonempty. -/
theorem floorBuyerFin_population_nonempty
    (hG : G.IsAdmissible) (v : Fin n) :
    (s.buyerSetFin G (s.floorBuyerSet G v)).Nonempty := by
  have ho := (hG.2.2 v).1
  have hF : 0 < s.floorBuyers (G.outNeighbors v).card := by
    rw [s.floorBuyers_eq_four_supply_add_one
      (G.outNeighbors v).card ho]
    omega
  apply Finset.card_pos.mp
  rw [s.buyerSetFin_card G (s.floorBuyerSet G v),
    s.floorBuyerSet_card G v]
  exact hF

/-- The named floor-reference group is nonempty after Fin transport. -/
theorem floorBuyerFin_reference_nonempty
    (hG : G.IsAdmissible) (v : Fin n) :
    (s.goodSetFin G hG (s.floorReferenceGoodSet G v)).Nonempty := by
  apply Finset.card_pos.mp
  rw [s.goodSetFin_card G hG (s.floorReferenceGoodSet G v)]
  exact Finset.card_pos.mpr (s.floorReferenceGoodSet_nonempty G v)

end ThresholdMarketScale
end FairDivision.FE.Hardness
