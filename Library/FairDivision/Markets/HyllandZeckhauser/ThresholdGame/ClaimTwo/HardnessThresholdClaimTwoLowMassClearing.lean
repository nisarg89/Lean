import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleClearing
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowSupply
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowWireCount

/-!
# Low-good quantity clearing for Claim 2

The restricted-HZ zero-value rule makes every low-good payment come from
one of the lower-link, floor, or outgoing-wire populations.  Since the
equalized group has a strictly positive common price, the exact revenue
identity may be cancelled to obtain an exact quantity identity.  Row
normalization bounds the outgoing-wire quantity by its population count.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The outgoing role filter is the already defined source-wire fiber. -/
theorem lowTargetOutgoingPayers_eq_sourceWireBuyerSet (v : Fin n) :
    s.targetRolePayersFin G
        (fun r => ∃ w : Fin n, r = .wire v w) =
      s.buyerSetFin G (s.sourceWireBuyerSet G v) := by
  classical
  ext i
  simp only [targetRolePayersFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ((s.mem_buyerSetFin_iff G (s.sourceWireBuyerSet G v) i).trans
    (by simp only [sourceWireBuyerSet, Finset.mem_filter,
      Finset.mem_univ, true_and])).symm

/-- A uniform price converts selected expenditure into price times
selected quantity. -/
theorem lowTarget_payment_eq_price_mul_mass
    (hG : G.IsAdmissible) (v : Fin n)
    (I : Finset (Fin (s.marketSize G)))
    (q : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hprice : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g = q) :
    (∑ i ∈ I,
      ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) =
      q * (∑ i ∈ I,
        bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) := by
  classical
  simp only [bundleMass]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [hprice g hg]

/-- Exact quantity clearing for a positive-price low group. -/
theorem lowTarget_mass_eq_namedPopulations
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q : ℝ) (hq : 0 < q)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g = q) :
    (s.lowGoods (G.outNeighbors v).card : ℝ) =
      (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
        bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) +
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) +
      (∑ i ∈ s.buyerSetFin G (s.sourceWireBuyerSet G v),
        bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) := by
  classical
  have hrev := s.lowTarget_revenue_eq_rolePayments
    G hG v ε x p hHZ
  rw [s.middleTargetLowerPayers_eq_named G v,
    s.middleTargetFloorPayers_eq_named G v,
    s.lowTargetOutgoingPayers_eq_sourceWireBuyerSet G v] at hrev
  have hgoods :
      (∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g) =
        q * (s.lowGoods (G.outNeighbors v).card : ℝ) := by
    calc
      (∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g) =
          ∑ _g ∈ s.goodSetFin G hG (s.lowGoodSet G v), q := by
            apply Finset.sum_congr rfl
            intro g hg
            exact hprice g hg
      _ = ((s.goodSetFin G hG (s.lowGoodSet G v)).card : ℝ) * q := by simp
      _ = q * (s.lowGoods (G.outNeighbors v).card : ℝ) := by
        rw [s.goodSetFin_card G hG, s.lowGoodSet_card G v]
        ring
  have hmul : q * (s.lowGoods (G.outNeighbors v).card : ℝ) =
      q * ((∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
          bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) +
        (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
          bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) +
        (∑ i ∈ s.buyerSetFin G (s.sourceWireBuyerSet G v),
          bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i)) := by
    rw [← hgoods, hrev]
    rw [s.lowTarget_payment_eq_price_mul_mass G hG v
        (s.buyerSetFin G (s.lowerBuyerSet G v)) q x p hprice,
      s.lowTarget_payment_eq_price_mul_mass G hG v
        (s.buyerSetFin G (s.floorBuyerSet G v)) q x p hprice,
      s.lowTarget_payment_eq_price_mul_mass G hG v
        (s.buyerSetFin G (s.sourceWireBuyerSet G v)) q x p hprice]
    ring
  exact mul_left_cancel₀ (ne_of_gt hq) hmul

/-- Each outgoing wire row receives at most one unit of its source's
low goods; this uses only the matching row equation. -/
theorem sourceWire_lowMass_le_population
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (∑ i ∈ s.buyerSetFin G (s.sourceWireBuyerSet G v),
      bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) ≤
      (s.wireMultiplicity * (G.outNeighbors v).card : ℝ) := by
  classical
  let I := s.buyerSetFin G (s.sourceWireBuyerSet G v)
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  have hrow (i : Fin (s.marketSize G)) (hi : i ∈ I) :
      bundleMass x L i ≤ 1 := by
    calc
      bundleMass x L i = ∑ g ∈ L, x i g := rfl
      _ ≤ ∑ g : Fin (s.marketSize G), x i g := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ L
        · intro g _ _
          exact hHZ.1.1 i g
      _ = 1 := hHZ.1.2.1 i
  have hsum : (∑ i ∈ I, bundleMass x L i) ≤ (I.card : ℝ) := by
    calc
      (∑ i ∈ I, bundleMass x L i) ≤ ∑ _i ∈ I, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hrow i hi
      _ = (I.card : ℝ) := by simp
  have hcard : I.card ≤ s.wireMultiplicity * (G.outNeighbors v).card := by
    rw [s.buyerSetFin_card G]
    exact s.sourceWireBuyerSet_card_le G v
  have hcardR : (I.card : ℝ) ≤
      (s.wireMultiplicity * (G.outNeighbors v).card : ℝ) := by
    exact_mod_cast hcard
  exact hsum.trans hcardR

end ThresholdMarketScale
end FairDivision.FE.Hardness
