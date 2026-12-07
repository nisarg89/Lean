import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdActualWireSwitchError
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdActualIdealWireMarket
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoEqualizedWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoComparisonBudget

/-!
# Actual target-wire error at the Claim 2 switch scale

The Claim 1/2 effective high-price interval supplies every high-price
cutoff used by the named incoming and outgoing wire-row estimates.  Their
only remaining price inputs are the sharp `q≈m/2≈P/4` comparisons for the
actual low and middle good groups at the separate comparison tolerance
`η_cmp=η_ref+25000kε`.  The formula is the literal target-wire
payment in the restricted-HZ market, with no ideal-payment equality assumed.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual incident-wire account is close to the ideal signed account
with a concrete degree-times-`K` bound.  The price field is the decoder's
actual high-group minimum price. -/
theorem targetWirePaymentFin_actualIdealSwitchError
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε : ℝ) (he : e ≤ 1 / 10000000) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (q m : Fin n → ℝ)
    (hq0 : ∀ u : Fin n, 0 ≤ q u)
    (hqm : ∀ u : Fin n, |q u - m u / 2| ≤
      ((s.referenceTolerance : ℚ) : ℝ) + 25000 * (s.k : ℝ) * ε)
    (hmP : ∀ u : Fin n,
      |m u - s.highGroupMinimumPrice G hG p u / 2| ≤
      ((s.referenceTolerance : ℚ) : ℝ) + 25000 * (s.k : ℝ) * ε)
    (gL gH : Fin n → Fin (s.marketSize G))
    (hgL : ∀ u : Fin n,
      gL u ∈ s.goodSetFin G hG (s.lowGoodSet G u))
    (hgH : ∀ u : Fin n,
      gH u ∈ s.goodSetFin G hG (s.highGoodSet G u))
    (hpriceL : ∀ u : Fin n,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q u)
    (hpriceH : ∀ u : Fin n,
      ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G u),
        p g = s.highGroupMinimumPrice G hG p u) :
    |s.targetWirePaymentFin G hG v x p -
      ((∑ w ∈ G.outNeighbors v,
          ((s.wireMultiplicity : ℝ) -
            ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
              (s.highGroupMinimumPrice G hG p v)
              (s.highGroupMinimumPrice G hG p w))) +
        (∑ u ∈ G.inNeighbors v,
          ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
            (s.highGroupMinimumPrice G hG p u)
            (s.highGroupMinimumPrice G hG p v)))| ≤
      ((G.outNeighbors v).card : ℝ) *
          ((s.wireMultiplicity : ℝ) *
            (35 * ε + 6 * (((s.referenceTolerance : ℚ) : ℝ) +
              25000 * (s.k : ℝ) * ε))) +
        ((G.inNeighbors v).card : ℝ) *
          ((s.wireMultiplicity : ℝ) *
            (25 * ε + 6 * (((s.referenceTolerance : ℚ) : ℝ) +
              25000 * (s.k : ℝ) * ε))) := by
  let P : Fin n → ℝ := s.highGroupMinimumPrice G hG p
  let η : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
    25000 * (s.k : ℝ) * ε
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hη0 : 0 ≤ η := by
    dsimp [η]
    exact s.comparisonTolerance_nonneg ε hε0
  have heWindow : e ≤ 1 / 1000000 := by linarith
  have hsmall (u : Fin n) :=
    s.highGroupMinimumPrice_smallWindow_of_restrictedHZ
      G hG u e ε heWindow hε haccuracy x p hHZ
  have hη : η ≤ ((s.upperEndpoint : ℝ) -
      (s.lowerEndpoint : ℝ)) / 10000 := by
    dsimp [η]
    exact s.comparisonTolerance_le_gap_div_tenThousand
      e ε he hε0 haccuracy
  have hPlo (u : Fin n) : 7 / 2 ≤ P u := (hsmall u).2.2.1
  have hPhi (u : Fin n) : P u ≤ 22 / 5 := (hsmall u).2.2.2
  have hPcap (u : Fin n) : P u ≤ (s.upperEndpoint : ℝ) + η := by
    have hwindow := (s.highGroupMinimumPrice_effectiveWindow_of_restrictedHZ
      G hG u e ε (by linarith : e ≤ 1) hε haccuracy x p hHZ).2
    have hdom := s.effectiveWindowTolerance_le_comparisonTolerance ε hε0
    exact hwindow.trans (by dsimp [η]; linarith only [hdom])
  have hout := s.outgoingWireFin_actualIdealLowPaymentError_of_sharpClaimTwo
    G hG v ε η (q v) (m v) P hε0 hη0 hη
    (hPlo v) (hPhi v) (hPcap v)
    (fun w _ => hPlo w) (fun w _ => (hPhi w).trans (by norm_num))
    (hq0 v) (hqm v) (hmP v)
    x p hHZ (gL v) (hgL v) (fun w => gH w.1)
    (fun w => hgH w.1) (hpriceL v)
    (fun w => hpriceH w.1)
  have hin := s.incomingWireFin_actualIdealPaymentError_of_sharpClaimTwo
    G hG v ε η q m P hε0 hη0 hη
    (fun u _ => hPlo u) (fun u _ => hPhi u)
    (hPlo v) ((hPhi v).trans (by norm_num))
    (fun u _ => hPcap u) (fun u _ => hq0 u)
    (fun u _ => hqm u) (fun u _ => hmP u)
    x p hHZ (fun u => gL u.1) (fun u => hgL u.1)
    (gH v) (hgH v) (fun u => hpriceL u.1) (hpriceH v)
  have hwire := s.targetWirePaymentFin_actualIdealMarketError
    G hG v x p P
    (((G.outNeighbors v).card : ℝ) *
      ((s.wireMultiplicity : ℝ) * (35 * ε + 6 * η)))
    (((G.inNeighbors v).card : ℝ) *
      ((s.wireMultiplicity : ℝ) * (25 * ε + 6 * η)))
    hout hin
  simpa only [P, η] using hwire

end ThresholdMarketScale
end FairDivision.FE.Hardness
