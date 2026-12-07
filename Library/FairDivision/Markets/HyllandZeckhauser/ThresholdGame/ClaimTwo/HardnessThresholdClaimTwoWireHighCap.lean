import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighPriceCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighBuyerPayment

/-!
# Claim 2 high-price cap with actual incoming-wire population

The upper-buyer positive-payment premise is discharged by high-good clearing
and the exact incoming-wire `≤9` bound. Both reference groups use the actual
market rows. The remaining smallness premise is a concrete bound on the
upper-buyer population times `ε`, which must be checked against the
manuscript's chosen approximation parameter.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The same `kε` bound used for incoming-wire spending already
controls the number of actual upper buyers. No independent population
smallness hypothesis is needed at the high-price cap. -/
theorem upperBuyerFin_population_mul_error_le_oneTwoHundred
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : (s.k : ℝ) * ε ≤ 1 / 2000) :
    ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε ≤ 1 / 200 := by
  have hdeg : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hprod := Nat.mul_le_mul_left (4 * s.k) hdeg
  have hcard : (s.buyerSetFin G (s.upperBuyerSet G v)).card ≤
      8 * s.k := by
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    unfold upperBuyers
    omega
  have hcardR :
      (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) ≤
        8 * (s.k : ℝ) := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcardR hε
  refine hmul.trans ?_
  calc
    (8 * (s.k : ℝ)) * ε = 8 * ((s.k : ℝ) * ε) :=
      mul_assoc _ _ _
    _ ≤ 8 * (1 / 2000) :=
      mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ ≤ 1 / 200 := by norm_num

/-- The manuscript's first Claim 2 comparison, now specialized to the
actual incoming wires and the actual upper-buyer demand dual. -/
theorem upperBuyerFin_highPrice_cap_of_incomingWires
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P rF rU δ : ℝ) (q : Fin n → ℝ)
    (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hP : 7 / 2 ≤ P)
    (hδ : δ = 3 / (16 * (s.k : ℝ)))
    (hwireSmall : (s.k : ℝ) * ε ≤ 1 / 2000)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG
      (s.highGoodSet G v), p g = P)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hpriceL : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q u)
    (hqhi : ∀ u ∈ G.inNeighbors v, q u ≤ 11 / 10)
    (hqlower : ∀ u ∈ G.inNeighbors v,
      1 - δ - 59 * ε ≤ q u) :
    P ≤ 5 ∧
      P ≤ ((s.upperEndpoint : ℚ) : ℝ) +
        ((s.referenceTolerance : ℚ) : ℝ) +
        (((s.upperEndpoint : ℚ) : ℝ) +
          ((s.referenceTolerance : ℚ) : ℝ)) * ε +
        84 * (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε) := by
  obtain ⟨β, μ, hdual⟩ := s.exists_upperBuyerFin_commonDemandDual
    G hG v ε x p hHZ
  have hμ := s.upperBuyerCommonDual_mu_zero_of_referenceFloors
    G hG v ε rF rU β μ hε hεhi x p hHZ hpriceF hpriceU hdual
  have hpositive := s.upperBuyer_highTargetExpenditure_ge_half_of_HZ
    G hG v ε P δ q hε hP hδ hwireSmall x p hHZ
    hpriceH hpriceL hqhi hqlower
  rw [s.highTargetUpperPayersFin_eq_upperBuyerSetFin G v] at hpositive
  have hupperSmall := s.upperBuyerFin_population_mul_error_le_oneTwoHundred
    G hG v ε hε hwireSmall
  exact s.upperBuyerFin_highPrice_cap_of_positivePayment
    G hG v ε P rU β μ hε hεhi (by linarith) hμ hupperSmall
    x p hHZ hpriceH hpriceU hdual hpositive

end ThresholdMarketScale
end FairDivision.FE.Hardness
