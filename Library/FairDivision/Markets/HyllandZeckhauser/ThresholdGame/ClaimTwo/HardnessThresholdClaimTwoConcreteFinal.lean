import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoCanonicalAssembly

/-!
# Section 4 mathematical reduction endpoint

This theorem removes the routine admissibility and `ε≤1/100`
hypotheses from the circuit answer bridge. The certificate's remaining
Section 4 obligations are the bit-level market producer, rational HZ
answer codec, and machine-time reduction. The mathematical price
analysis used here is written in the imported source modules but has not
been elaborated under the user's zero-build instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Every restricted approximate HZ answer to the explicit market of
a well-formed Pure-Circuit instance yields a circuit solution, at the
selected small accuracy scale. -/
theorem pureCircuit_solution_of_thresholdMarket_sourceAccuracy
    (s : ThresholdMarketScale)
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (hr : 1000 ≤ s.r)
    (e ε : ℝ) (he : e ≤ 1 / 1000000000000)
    (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize (thresholdGraphOfPureCircuit C)) →
      Fin (s.marketSize (thresholdGraphOfPureCircuit C)) → ℝ)
    (p : Fin (s.marketSize (thresholdGraphOfPureCircuit C)) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε
      (s.marketValueFin (thresholdGraphOfPureCircuit C)
        (thresholdGraphOfPureCircuit_isAdmissible C hpositive hC)) x p) :
    C.IsSolution (fun v =>
      thresholdDecode ((1 : ℝ) / 200)
        ((s.decodeThreshold (thresholdGraphOfPureCircuit C)
          (thresholdGraphOfPureCircuit_isAdmissible C hpositive hC)
          (hzGroupMinimumPrice
            (s.marketGoodGroupTag (thresholdGraphOfPureCircuit C)
              (thresholdGraphOfPureCircuit_isAdmissible C hpositive hC)) p))
          (thresholdGadgetVertexEquiv n gates (thresholdOriginal v)))) := by
  let hG : (thresholdGraphOfPureCircuit C).IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
  exact pureCircuit_solution_of_restrictedHZ_sourceAccuracy
    C s hC hG hr e ε he hε haccuracy x p hHZ

end FairDivision.FE.Hardness
