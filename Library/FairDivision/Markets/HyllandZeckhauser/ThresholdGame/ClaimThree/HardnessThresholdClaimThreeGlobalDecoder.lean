import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeNamedRepresentatives
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdActualIdealWireSwitchMarket

/-!
# All-vertex Claim 3 threshold decoder from market price estimates

This module combines the repaired local account, the existing incident
wire error, and finite representatives to give the threshold-game
solution for every vertex at once.  Its hypotheses still expose the
uniform sharp Claim 2 comparisons, equalized group prices, and the
final numerical hierarchy.  Those market claims must be discharged
before this is an unconditional Section 4 hardness theorem.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The manuscript's enlarged comparison tolerance. -/
def claimThreeComparisonTolerance
    (s : ThresholdMarketScale) (ε : ℝ) : ℝ :=
  (s.referenceTolerance : ℝ) + 25000 * (s.k : ℝ) * ε

/-- The explicit sum of outgoing and incoming incident-wire errors at a
vertex.  The coefficients are exactly those of the existing market
wire-payment theorem. -/
def claimThreeWireError {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (ε : ℝ) (v : Fin n) : ℝ :=
  ((G.outNeighbors v).card : ℝ) *
      ((s.wireMultiplicity : ℝ) *
        (35 * ε + 6 * s.claimThreeComparisonTolerance ε)) +
    ((G.inNeighbors v).card : ℝ) *
      ((s.wireMultiplicity : ℝ) *
        (25 * ε + 6 * s.claimThreeComparisonTolerance ε))

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual price vector solves the source threshold game once the
all-vertex Claim 2 comparisons and the final parameter inequalities
are available.  The common demand duals, reference windows, wire
payment bound, and local target-account implication are proved within
this theorem. -/
theorem thresholdSolution_of_marketClaimTwoAndNumerics
    (hG : G.IsAdmissible)
    (e ε : ℝ) (he : e ≤ 1 / 10000000) (hε : 0 < ε)
    (hεhi : ε ≤ 1 / 100)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (q m rF rU : Fin n → ℝ)
    (hpriceF : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v),
      p g = rF v)
    (hpriceL : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.lowGoodSet G v), p g = q v)
    (hpriceM : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.middleGoodSet G v), p g = m v)
    (hpriceH : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.highGoodSet G v),
      p g = s.highGroupMinimumPrice G hG p v)
    (hpriceU : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v),
      p g = rU v)
    (hqm : ∀ v : Fin n,
      |q v - m v / 2| ≤ s.claimThreeComparisonTolerance ε)
    (hmP : ∀ v : Fin n,
      |m v - s.highGroupMinimumPrice G hG p v / 2| ≤
        s.claimThreeComparisonTolerance ε)
    (hmargin : ∀ v : Fin n,
      2 *
        (((s.lowGoods (G.outNeighbors v).card : ℝ) *
            (3 * s.claimThreeComparisonTolerance ε / 2) +
          (s.middleGoods (G.outNeighbors v).card : ℝ) *
            s.claimThreeComparisonTolerance ε +
          s.claimThreeWireError G ε v) / 2 + 1 / 4000) <
            (1 : ℝ) / 200)
    (hpositiveSmall : ∀ v : Fin n,
      (64 * ε * 3 *
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) /
          (((1 : ℝ) / 200) *
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
        6 * ((s.targetRolePayersFin G
          (fun r => r = .lower v)).card : ℝ) * ε ≤
          (1 : ℝ) / 200)
    (hnegativeSmall : ∀ v : Fin n,
      5 * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
        (120 * ε *
          ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) /
            (((1 : ℝ) / 200) *
              ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
        6 * ((s.targetRolePayersFin G
          (fun r => r = .lower v)).card : ℝ) * ε ≤
          (1 : ℝ) / 200) :
    G.IsThresholdSolution ((1 : ℝ) / 200)
      (s.decodeThreshold G hG p) := by
  classical
  have hη : s.claimThreeComparisonTolerance ε ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10000 := by
    exact s.comparisonTolerance_le_gap_div_tenThousand
      e ε he (le_of_lt hε) haccuracy
  let gL : Fin n → Fin (s.marketSize G) := fun u =>
    Classical.choose (s.lowGoodSetFin_nonempty G hG u)
  let gH : Fin n → Fin (s.marketSize G) := fun u =>
    Classical.choose (s.highGoodSetFin_nonempty G hG u)
  have hgL (u : Fin n) :
      gL u ∈ s.goodSetFin G hG (s.lowGoodSet G u) :=
    Classical.choose_spec (s.lowGoodSetFin_nonempty G hG u)
  have hgH (u : Fin n) :
      gH u ∈ s.goodSetFin G hG (s.highGoodSet G u) :=
    Classical.choose_spec (s.highGoodSetFin_nonempty G hG u)
  have hq0 (u : Fin n) : 0 ≤ q u := by
    have hwindow := s.highGroupMinimumPrice_smallWindow_of_restrictedHZ
      G hG u e ε (by linarith : e ≤ 1 / 1000000)
      hε haccuracy x p hHZ
    have hcoarse := s.lowMiddle_coarseBounds_of_sharpClaimTwo
      (s.highGroupMinimumPrice G hG p u) (q u) (m u)
      (s.claimThreeComparisonTolerance ε)
      hwindow.2.2.1 hwindow.2.2.2 hη (hqm u) (hmP u)
    linarith [hcoarse.1]
  have hlocal (v : Fin n) :
      s.LocalThresholdImplications G hG ((1 : ℝ) / 200) p v := by
    obtain ⟨_, gM, gHv, gR, _, hgM, hgHv, hgR⟩ :=
      s.claimThree_namedGoodRepresentatives G hG v
    have hwire := s.targetWirePaymentFin_actualIdealSwitchError
      G hG v e ε he hε haccuracy x p hHZ q m
      hq0
      (fun u => by simpa only [claimThreeComparisonTolerance] using hqm u)
      (fun u => by simpa only [claimThreeComparisonTolerance] using hmP u)
      gL gH hgL hgH hpriceL hpriceH
    exact s.localThresholdImplications_of_marketClaimTwoAndWire
      G hG v gR gHv gM hgR hgHv hgM
      e ε (s.highGroupMinimumPrice G hG p v)
      (q v) (m v) (rF v) (rU v)
      (s.claimThreeWireError G ε v)
      he hε hεhi haccuracy
      (by simpa only [claimThreeComparisonTolerance] using hqm v)
      (by simpa only [claimThreeComparisonTolerance] using hmP v)
      (by simpa only [claimThreeWireError,
        claimThreeComparisonTolerance] using hmargin v)
      x p hHZ rfl (hpriceF v) (hpriceL v)
      (hpriceM v) (hpriceH v) (hpriceU v)
      (by simpa only [claimThreeWireError,
        claimThreeComparisonTolerance] using hwire)
      (hpositiveSmall v) (hnegativeSmall v)
  exact s.thresholdSolution_of_localImplications
    G hG ((1 : ℝ) / 200) p hlocal

end ThresholdMarketScale
end FairDivision.FE.Hardness
