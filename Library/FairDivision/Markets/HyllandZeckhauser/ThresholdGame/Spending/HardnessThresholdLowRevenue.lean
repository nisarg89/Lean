import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowWireCount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneLowCeiling

/-!
# Actual low-good revenue bound and coarse Claim 1 ceiling

Restricted HZ removes all zero-value expenditure. The only remaining
nontrivial premise is the floor buyers' expenditure on low goods above the
floor switch. The source paper bounds that expenditure from their common
positive reduced slack; the market-specific count and revenue steps are
separated here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Actual low-group supply is funded by floor-buyer low expenditure,
outgoing-wire budgets, and lower-link budgets. -/
theorem lowGood_revenue_le_floorExpenditurePlusNamedBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.lowGoodSet G v), p g = q) :
    (s.lowGoods (G.outNeighbors v).card : ℝ) * q ≤
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) +
      (((s.wireMultiplicity * (G.outNeighbors v).card : ℕ) : ℝ) +
        (s.lowerLinks (G.inNeighbors v).card : ℝ)) * (1 + ε) := by
  have hraw := s.lowGood_revenue_le_floorExpenditurePlusBudgets
    G hG v ε q x p hHZ hprice
  have hcardNat := s.sourceWireBuyerSet_card_le G v
  have hcard : ((s.sourceWireBuyerSet G v).card : ℝ) ≤
      ((s.wireMultiplicity * (G.outNeighbors v).card : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hmul := mul_le_mul_of_nonneg_right hcard
    (by linarith : 0 ≤ 1 + ε)
  nlinarith [hraw, hmul]

/-- The actual low-price coarse ceiling above the floor switch, once the
floor buyers' low expenditure has been bounded by one. No outside-spending
allowance is needed in restricted HZ. -/
theorem lowGoodPrice_le_elevenTenths_of_floorExpenditure
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.lowGoodSet G v), p g = q)
    (hfloorSpend :
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) ≤ 1) :
    q ≤ 11 / 10 := by
  have hH : (s.lowGoodSet G v).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.lowGoodSet_card G v]
    unfold lowGoods
    have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
    omega
  obtain ⟨g, hg⟩ := hH
  have hq : 0 ≤ q := by
    have hg' := (s.mem_goodSetFin_iff G hG
      (s.lowGoodSet G v) ((s.goodEquivFin G hG) g)).mpr (by simpa using hg)
    have hp := hHZ.2.1 ((s.goodEquivFin G hG) g)
    rw [hprice _ hg'] at hp
    exact hp
  have hrev := s.lowGood_revenue_le_floorExpenditurePlusNamedBudgets
    G hG v ε q hε x p hHZ hprice
  have hnamed :
      q * (s.lowGoods (G.outNeighbors v).card : ℝ) ≤
        ((s.wireMultiplicity * (G.outNeighbors v).card : ℕ) : ℝ) *
            (1 + ε) +
          (s.lowerLinks (G.inNeighbors v).card : ℝ) *
            (1 + ε) + 1 := by
    nlinarith [hrev, hfloorSpend]
  exact s.floorLowPrice_le_elevenTenths_of_revenue G hG v
    q ε 0 hq hε hεhi (by norm_num) (by simpa using hnamed)

end ThresholdMarketScale
end FairDivision.FE.Hardness
