import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoSwitchScale
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireActualError
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdOutgoingWireActualError

/-!
# Named wire-row payment errors from sharp Claim 2 comparisons

This file applies the actual numbered wire-buyer estimates to the market's
low and high prices.  At each source, the two Claim 2 comparisons give
`|q-P/4| ≤ 3η/2`, and the effective high-price window gives `q<1`.
The incoming and outgoing payment errors are then respectively
`indegree*K*(25ε+6η)` and `outdegree*K*(35ε+6η)`.

The sharp comparison hypotheses are the remaining market clearing gates;
this file does not assert that they already follow from restricted HZ.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Incoming named wire rows: actual high expenditure versus the ideal
encoded payment, after the Claim 2 price comparisons are supplied for
each predecessor. -/
theorem incomingWireFin_actualIdealPaymentError_of_sharpClaimTwo
    (hG : G.IsAdmissible) (v : Fin n)
    (ε η : ℝ) (q m P : Fin n → ℝ)
    (hε : 0 ≤ ε) (hη0 : 0 ≤ η)
    (hη : η ≤ (((s.upperEndpoint : ℚ) : ℝ) -
      ((s.lowerEndpoint : ℚ) : ℝ)) / 10000)
    (hPlo : ∀ u ∈ G.inNeighbors v, 7 / 2 ≤ P u)
    (hPhi : ∀ u ∈ G.inNeighbors v, P u ≤ 22 / 5)
    (hPtargetLo : 7 / 2 ≤ P v) (hPtargetHi : P v ≤ 5)
    (hPcap : ∀ u ∈ G.inNeighbors v,
      P u ≤ (s.upperEndpoint : ℝ) + η)
    (hq0 : ∀ u ∈ G.inNeighbors v, 0 ≤ q u)
    (hqm : ∀ u ∈ G.inNeighbors v, |q u - m u / 2| ≤ η)
    (hmP : ∀ u ∈ G.inNeighbors v, |m u - P u / 2| ≤ η)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (gL : (u : G.inNeighbors v) → Fin (s.marketSize G))
    (hgL : ∀ u : G.inNeighbors v,
      gL u ∈ s.goodSetFin G hG (s.lowGoodSet G u.1))
    (gH : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (hpriceL : ∀ u : G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u.1), p g = q u.1)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P v) :
    |(∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) -
      ∑ u : G.inNeighbors v,
        ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
          (P u.1) (P v)| ≤
      ((G.inNeighbors v).card : ℝ) *
        ((s.wireMultiplicity : ℝ) * (25 * ε + 6 * η)) := by
  have hqhi : ∀ u ∈ G.inNeighbors v, q u ≤ 11 / 10 := by
    intro u hu
    have hlt := s.lowPrice_lt_one_of_effectiveWindow_sharpClaimTwo
      (q u) (m u) (P u) η hη (hPcap u hu)
      (hqm u hu) (hmP u hu)
    linarith
  have hq1 : ∀ u ∈ G.inNeighbors v, q u < 1 := by
    intro u hu
    exact s.lowPrice_lt_one_of_effectiveWindow_sharpClaimTwo
      (q u) (m u) (P u) η hη (hPcap u hu)
      (hqm u hu) (hmP u hu)
  have hPquarter0 : ∀ u ∈ G.inNeighbors v, 0 ≤ P u / 4 := by
    intro u hu
    linarith [hPlo u hu]
  have hPquarterHi : ∀ u ∈ G.inNeighbors v, P u / 4 ≤ 11 / 10 := by
    intro u hu
    linarith [hPhi u hu]
  have hqDiff : ∀ u ∈ G.inNeighbors v,
      |q u - P u / 4| ≤ 3 * η / 2 := by
    intro u hu
    exact quarterPrice_error_of_sharpClaimTwo
      (q u) (m u) (P u) η (hqm u hu) (hmP u hu)
  have hE : 0 ≤ 3 * η / 2 := by linarith
  have hraw := s.incomingWireFin_actualIdealPaymentError G hG v
    ε (P v) (3 * η / 2) q P hε hPtargetLo hPtargetHi hE
    hq0 hqhi hq1 hPquarter0 hPquarterHi hqDiff
    x p hHZ gL hgL gH hgH hpriceL hpriceH
  calc
    _ ≤ ((G.inNeighbors v).card : ℝ) *
        ((s.wireMultiplicity : ℝ) *
          (25 * ε + 4 * (3 * η / 2))) := hraw
    _ = ((G.inNeighbors v).card : ℝ) *
        ((s.wireMultiplicity : ℝ) * (25 * ε + 6 * η)) := by ring

/-- Outgoing named wire rows: actual low expenditure versus the ideal
complementary payment, using the same source price comparison. -/
theorem outgoingWireFin_actualIdealLowPaymentError_of_sharpClaimTwo
    (hG : G.IsAdmissible) (v : Fin n)
    (ε η : ℝ) (q m : ℝ) (P : Fin n → ℝ)
    (hε : 0 ≤ ε) (hη0 : 0 ≤ η)
    (hη : η ≤ (((s.upperEndpoint : ℚ) : ℝ) -
      ((s.lowerEndpoint : ℚ) : ℝ)) / 10000)
    (hPsourceLo : 7 / 2 ≤ P v) (hPsourceHi : P v ≤ 22 / 5)
    (hPcap : P v ≤ (s.upperEndpoint : ℝ) + η)
    (hPlo : ∀ w ∈ G.outNeighbors v, 7 / 2 ≤ P w)
    (hPhi : ∀ w ∈ G.outNeighbors v, P w ≤ 5)
    (hq0 : 0 ≤ q)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P v / 2| ≤ η)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (gL : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (gH : (w : G.outNeighbors v) → Fin (s.marketSize G))
    (hgH : ∀ w : G.outNeighbors v,
      gH w ∈ s.goodSetFin G hG (s.highGoodSet G w.1))
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g = q)
    (hpriceH : ∀ w : G.outNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G w.1), p g = P w.1) :
    |(∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion
          (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) -
      ∑ w : G.outNeighbors v,
        ((s.wireMultiplicity : ℝ) -
          ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
            (P v) (P w.1))| ≤
      ((G.outNeighbors v).card : ℝ) *
        ((s.wireMultiplicity : ℝ) * (35 * ε + 6 * η)) := by
  have hq1 : q < 1 :=
    s.lowPrice_lt_one_of_effectiveWindow_sharpClaimTwo
      q m (P v) η hη hPcap hqm hmP
  have hqhi : q ≤ 11 / 10 := by linarith
  have hPquarter0 : 0 ≤ P v / 4 := by linarith
  have hPquarterHi : P v / 4 ≤ 11 / 10 := by linarith
  have hqDiff : |q - P v / 4| ≤ 3 * η / 2 :=
    quarterPrice_error_of_sharpClaimTwo q m (P v) η hqm hmP
  have hE : 0 ≤ 3 * η / 2 := by linarith
  have hraw := s.outgoingWireFin_actualIdealLowPaymentError G hG v
    ε q (P v) (3 * η / 2) P hε hE hq0 hqhi hq1
    hPquarter0 hPquarterHi hqDiff hPlo hPhi
    x p hHZ gL hgL gH hgH hpriceL hpriceH
  calc
    _ ≤ ((G.outNeighbors v).card : ℝ) *
        ((s.wireMultiplicity : ℝ) *
          (35 * ε + 4 * (3 * η / 2))) := hraw
    _ = ((G.outNeighbors v).card : ℝ) *
        ((s.wireMultiplicity : ℝ) * (35 * ε + 6 * η)) := by ring

end ThresholdMarketScale
end FairDivision.FE.Hardness
