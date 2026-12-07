import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZFloorLowPopulation
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorAverageRows
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowRevenue

/-!
# Floor-buyer expenditure on low goods in the actual threshold market

This specializes the two-regime reduced-slack estimate to the manuscript's
floor-buyer and low-good rows. The dual multiplier lower bound and the
quantitative count-error conditions remain explicit, auditable premises.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The named floor population spends at most one on its low-good group
above the floor switch. The low price need not have an upper bound. -/
theorem floorBuyerFin_lowExpenditure_le_one
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q r β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hβ : 1 / 4 ≤ β) (hΔ : 0 < Δ)
    (hCεΔ : ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ Δ / 32)
    (hCε : ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ 1 / 16)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG
      (s.lowGoodSet G v), p g = q)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hswitch : r / 2 + Δ ≤ q) :
    (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) ≤ 1 := by
  classical
  let I := s.buyerSetFin G (s.floorBuyerSet G v)
  let S := s.goodSetFin G hG (s.lowGoodSet G v)
  have hI : I.Nonempty := s.floorBuyerFin_population_nonempty G hG v
  have hR : (s.goodSetFin G hG
      (s.floorReferenceGoodSet G v)).Nonempty :=
    s.floorBuyerFin_reference_nonempty G hG v
  obtain ⟨gR, hgR⟩ := hR
  have hq : 0 ≤ q := by
    have hS : (s.lowGoodSet G v).Nonempty := by
      apply Finset.card_pos.mp
      rw [s.lowGoodSet_card G v]
      unfold lowGoods
      have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
      omega
    obtain ⟨g, hg⟩ := hS
    have hg' : (s.goodEquivFin G hG) g ∈ S := by
      exact (s.mem_goodSetFin_iff G hG
        (s.lowGoodSet G v) ((s.goodEquivFin G hG) g)).mpr
          (by simpa using hg)
    have hp := hHZ.2.1 ((s.goodEquivFin G hG) g)
    rw [hpriceL _ hg'] at hp
    exact hp
  have hr := (s.floorReferencePrice_window_of_uniform G hG v
    ε r hε hεhi x p hHZ hpriceR).2
  have hμ : 0 ≤ μ := by
    obtain ⟨i, hi⟩ := hI
    exact (hdual i hi).2.2.1
  have hraw := hzFloorPopulation_lowExpenditure_le_one
    ε q r β μ Δ hε hq hr hβ hμ hΔ
    (s.marketValueFin G hG) x p hHZ I S hI gR
    hCεΔ hCε hdual (hpriceR gR hgR)
    (fun i hi => s.floorBuyerFin_referenceValue G hG v i gR hi hgR)
    hpriceL (fun i hi g hg => s.floorBuyerFin_lowValue G hG v i g hi hg)
    hswitch
  calc
    (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) =
        (∑ i ∈ I, ∑ g ∈ S, x i g * p g) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro g _
          ring
    _ ≤ 1 := hraw

/-- Claim 1's coarse low-price ceiling, with the exact floor-buyer
expenditure premise discharged by the selected-group slack estimate. -/
theorem lowGoodPrice_le_elevenTenths_of_floorDual
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q r β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hβ : 1 / 4 ≤ β) (hΔ : 0 < Δ)
    (hCεΔ : ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ Δ / 32)
    (hCε : ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ 1 / 16)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG
      (s.lowGoodSet G v), p g = q)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hswitch : r / 2 + Δ ≤ q) :
    q ≤ 11 / 10 := by
  exact s.lowGoodPrice_le_elevenTenths_of_floorExpenditure
    G hG v ε q hε hεhi x p hHZ hpriceL
      (s.floorBuyerFin_lowExpenditure_le_one G hG v
        ε q r β μ Δ hε hεhi hβ hΔ hCεΔ hCε
        x p hHZ hpriceR hpriceL hdual hswitch)

end ThresholdMarketScale
end FairDivision.FE.Hardness
