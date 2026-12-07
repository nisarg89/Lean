import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowerLowMass
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneLowMass
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowGapBudgets

/-!
# Low-price upper comparison from literal low-good clearing

If the low price is more than `η_cmp` above half the middle price,
lower-link low purchases and floor low purchases are each at most one
unit. Outgoing wires receive at most one unit per buyer. This cannot
clear the literal low supply `oK+64`. The proof uses the manuscript's
quantity contradiction and the restricted-market zero-value condition.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The floor-buyer low quantity is at most one under the half-gap and
the explicit floor-population error budget. -/
theorem floorBuyerFin_lowMass_le_one_of_middleGap
    (hG : G.IsAdmissible) (v : Fin n)
    (gR : Fin (s.marketSize G))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (ε rF q β μ η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 < η)
    (hβ : 1 / 4 ≤ β)
    (hgap : rF / 2 + η / 2 ≤ q)
    (hsmall : 16 *
      (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε) ≤ η)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : p gR = rF)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) :
    (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) ≤ 1 := by
  let M : ℝ :=
    ∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i
  have hraw := s.floorBuyerFin_lowMass_of_priceGap G hG v gR hgR
    ε rF q β μ (η / 2) hε (by linarith : 0 ≤ η / 2)
    hβ hgap x p hHZ hpriceR hpriceL hdual
  have hcharge : (η / 8) * M ≤
      2 * ε * ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) := by
    convert hraw using 1 <;> ring
  have hsmall' :
      2 * ε * ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) ≤
        η / 8 := by nlinarith [hsmall]
  by_contra hnot
  have hM : 1 < M := lt_of_not_ge hnot
  have hmul : η / 8 < (η / 8) * M := by
    have hηpos : 0 < η / 8 := div_pos hη (by norm_num)
    have := mul_lt_mul_of_pos_left hM hηpos
    simpa only [mul_one] using this
  exact (not_lt_of_ge (hcharge.trans hsmall')) hmul

/-- Actual low-group clearing rules out a price more than `η_cmp` above
half the middle price.  Claim 1 supplies the floor/middle comparison,
and the numerical gap charges are proved from the named market counts. -/
theorem lowPrice_le_halfMiddle_add_comparisonTolerance
    (hG : G.IsAdmissible) (v : Fin n)
    (gM gR : Fin (s.marketSize G))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (ε q m rF eWindow βL μL βF μF : ℝ)
    (hε : 0 ≤ ε)
    (hscaled : (s.k : ℝ) * ε ≤ 1 / 1000000)
    (hq : 0 < q)
    (hmFloor : rF - eWindow ≤ m)
    (hWindow : eWindow ≤
      ((s.referenceTolerance : ℚ) : ℝ) + 25000 * (s.k : ℝ) * ε)
    (hβL : 1 / 5 ≤ βL) (hβF : 1 / 4 ≤ βF)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hdualL : ∀ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βL μL)
    (hdualF : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βF μF) :
    q ≤ m / 2 +
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε) := by
  let η : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
    25000 * (s.k : ℝ) * ε
  have hη : 0 < η := s.comparisonTolerance_pos ε hε
  have hbudget := s.lowGap_populationBudgets G hG v ε hε hscaled
  by_contra hnot
  have hstrict : m / 2 + η < q := lt_of_not_ge hnot
  have hgapL : m / 2 + η ≤ q := le_of_lt hstrict
  have hgapF : rF / 2 + η / 2 ≤ q :=
    hzLowAboveMiddle_implies_floorGap q m rF eWindow η
      hmFloor hgapL (by simpa only [η] using hWindow)
  have hL := s.lowerBuyerFin_lowMass_le_one_of_middleGap
    G hG v gM hgM ε q m βL μL η hε hβL hη hgapL
    hbudget.1 x p hHZ hpriceL (hpriceM gM hgM) hdualL
  have hF := s.floorBuyerFin_lowMass_le_one_of_middleGap
    G hG v gR hgR ε rF q βF μF η hε hη hβF hgapF
    hbudget.2 x p hHZ (hpriceR gR hgR) hpriceL hdualF
  have hW := s.sourceWire_lowMass_le_population G hG v
    ε x p hHZ
  have hclear := s.lowTarget_mass_eq_namedPopulations G hG v
    ε q hq x p hHZ hpriceL
  have hsupply := s.lowGoods_real_ge_outgoingWireCount_add_sixtyFour
    (G.outNeighbors v).card
  exact hzClaimTwo_lowMass_contradiction
    (s.lowGoods (G.outNeighbors v).card : ℝ)
    (∑ i ∈ s.buyerSetFin G (s.sourceWireBuyerSet G v),
      bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i)
    (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i)
    (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i)
    (s.wireMultiplicity * (G.outNeighbors v).card : ℝ)
    (by linarith [hclear])
    (by simpa only [Nat.cast_mul] using hsupply) hW hL hF

end ThresholdMarketScale
end FairDivision.FE.Hardness
