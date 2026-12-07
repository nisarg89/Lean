import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetAdmissible
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketSourcePackage
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketFin
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketDecoderBasic
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetSolution
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLinearSize

/-!
# Pure-Circuit to the three-value restricted-HZ market

This is the mathematical instance and answer bridge in the FE Section 4
hardness chain. A well-formed restricted Pure-Circuit gives an admissible
threshold graph, whose explicit square market has the source-class and
three-value promises used by the manuscript. The answer theorem isolates
the one missing market-specific step: the local price decoder of the cited
HZ construction must prove LocalThresholdImplications from a restricted
equilibrium. No PPAD-hardness or machine-time claim is made here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The explicit threshold gadget and square market satisfy the FE
source-instance promises. This combines the already proved graph incidence
and market-class facts for the actual graph produced from the circuit. -/
theorem pureCircuit_thresholdMarket_sourcePromises
    (s : ThresholdMarketScale)
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4) :
    let G := thresholdGraphOfPureCircuit C
    ∃ hG : G.IsAdmissible,
      SourceClassCovered (s.marketValueFin G hG) ∧
      (∀ i g, s.marketValueFin G hG i g = 0 ∨
        s.marketValueFin G hG i g = 1 / 2 ∨
        s.marketValueFin G hG i g = 1) ∧
      ∃ g : Fin (s.marketSize G),
        ∀ i, s.marketValueFin G hG i g = 0 := by
  let G := thresholdGraphOfPureCircuit C
  let hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
  obtain ⟨hclass, _, hzero⟩ := s.marketValueFin_sourcePromises G hG
  refine ⟨hG, hclass, ?_, hzero⟩
  intro i g
  exact s.marketValueFin_threeValues G hG i g

/-- The explicit square market has linearly many rows and columns in
the threshold gadget's vertex count, for every fixed manuscript scale. -/
theorem pureCircuit_thresholdMarket_size_le
    (s : ThresholdMarketScale)
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4) :
    s.marketSize (thresholdGraphOfPureCircuit C) ≤
      (n + gates * 4) * s.perVertexBuyerBound := by
  exact s.marketSize_le_linear (thresholdGraphOfPureCircuit C)
    (thresholdGraphOfPureCircuit_isAdmissible C hpositive hC)

/-- A restricted-HZ answer to the actual three-value circuit market
decodes to a Pure-Circuit answer once the manuscript's local
price-to-threshold implication is established. The implication is displayed
as an explicit premise so that this composition does not conceal the
unproved HZ price analysis. -/
theorem pureCircuit_solution_of_restricted_thresholdMarket
    (s : ThresholdMarketScale)
    (hC : C.WellFormed)
    (hG : (thresholdGraphOfPureCircuit C).IsAdmissible)
    (κ ζ : ℝ) (hκ : κ < 1 / 6)
    (x : Fin (s.marketSize (thresholdGraphOfPureCircuit C)) →
      Fin (s.marketSize (thresholdGraphOfPureCircuit C)) → ℝ)
    (p : Fin (s.marketSize (thresholdGraphOfPureCircuit C)) → ℝ)
    (hHZ : IsRestrictedApproxHZ ζ
      (s.marketValueFin (thresholdGraphOfPureCircuit C) hG) x p)
    (hLocal :
      IsRestrictedApproxHZ ζ
        (s.marketValueFin (thresholdGraphOfPureCircuit C) hG) x
        (hzGroupMinimumPrice
          (s.marketGoodGroupTag (thresholdGraphOfPureCircuit C) hG) p) →
      ∀ v, s.LocalThresholdImplications
        (thresholdGraphOfPureCircuit C) hG κ
        (hzGroupMinimumPrice
          (s.marketGoodGroupTag (thresholdGraphOfPureCircuit C) hG) p) v) :
    C.IsSolution (fun v =>
      thresholdDecode κ
        ((s.decodeThreshold (thresholdGraphOfPureCircuit C) hG
          (hzGroupMinimumPrice
            (s.marketGoodGroupTag (thresholdGraphOfPureCircuit C) hG) p))
          (thresholdGadgetVertexEquiv n gates (thresholdOriginal v)))) := by
  let G := thresholdGraphOfPureCircuit C
  let p' := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  have hHZ' : IsRestrictedApproxHZ ζ (s.marketValueFin G hG) x p' :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ζ x p hHZ
  have hlocal : ∀ v, s.LocalThresholdImplications G hG κ p' v :=
    hLocal hHZ'
  have hthreshold :
      G.IsThresholdSolution κ (s.decodeThreshold G hG p') :=
    s.thresholdSolution_of_localImplications G hG κ p' hlocal
  exact thresholdGraphSolution_pureCircuit C κ
    (s.decodeThreshold G hG p') hC hκ hthreshold

end FairDivision.FE.Hardness
