import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetHZWordSize
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitWordReduction
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitWordSize

/-!
# Deterministic Pure-Circuit-to-HZ word reduction

This is the compositional semantic reduction intended for the final FE
certificate. The threshold graph is serialized first; the HZ market is then
serialized in prefix-block buyer and good order. Every accepted HZ answer is
translated back to a Pure-Circuit solution word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Total semantic instance map from Pure-Circuit words to prefix-block
three-value HZ market words. -/
def pureCircuitWordToOffsetHZMarketWord
    (s : ThresholdMarketScale) (circuitWord : List Bool) : List Bool :=
  thresholdGraphWordToOffsetHZMarketWord s
    (pureCircuitToThresholdWord circuitWord)

/-- Total semantic answer map, including malformed-word behavior. -/
def offsetHZToPureCircuitAnswerWord
    (s : ThresholdMarketScale)
    (words : List Bool × List Bool) : List Bool :=
  thresholdToPureCircuitAnswerWord
    (words.1,
      offsetHZToThresholdAnswerWord s
        (pureCircuitToThresholdWord words.1, words.2))

/-- Canonical restricted circuits yield exactly the deterministically
numbered threshold-market valuation file. -/
theorem pureCircuitWordToOffsetHZMarketWord_on_canonical
    {n m : ℕ} (s : ThresholdMarketScale)
    (C : PureCircuit n m) (hC : C.WellFormed)
    (hpositive : 0 < n + m * 4) :
    let G := thresholdGraphOfPureCircuit C
    let hG := thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
    pureCircuitWordToOffsetHZMarketWord s (pureCircuitBits C) =
      FairDivision.FE.rationalInstanceBits
        (s.marketValueFinOffset G hG) := by
  dsimp only
  unfold pureCircuitWordToOffsetHZMarketWord
  rw [pureCircuitToThresholdWord_on_canonical C hC]
  exact thresholdGraphWordToOffsetHZMarketWord_on_canonical
    s (thresholdGraphOfPureCircuit C)
      (thresholdGraphOfPureCircuit_isAdmissible C hpositive hC)

/-- All-answer soundness for the composed deterministic word reduction. -/
theorem offsetHZToPureCircuitAnswerWord_sound
    {n m : ℕ} (C : PureCircuit n m)
    (hpositive : 0 < n + m * 4) (hC : C.WellFormed)
    (s : ThresholdMarketScale) (ζ : ℚ)
    (hzAnswerWord : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation ζ
      (pureCircuitWordToOffsetHZMarketWord s (pureCircuitBits C))
      hzAnswerWord)
    (hlocal :
      let G := thresholdGraphOfPureCircuit C
      let hG := thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
      ∀ (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℚ)
        (p : Fin (s.marketSize G) → ℚ),
        IsRestrictedApproxHZRational (ζ : ℝ)
          (s.marketValueFin G hG) x p →
        ∀ v : Fin (n + m * 4),
          s.LocalThresholdImplications G hG
            (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v) :
    C.IsSolutionWord
      (offsetHZToPureCircuitAnswerWord s
        (pureCircuitBits C, hzAnswerWord)) := by
  let G := thresholdGraphOfPureCircuit C
  let hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
  have hmarket : restrictedHZThreeValueWordRelation ζ
      (thresholdGraphWordToOffsetHZMarketWord s (thresholdGraphBits G))
      hzAnswerWord := by
    unfold pureCircuitWordToOffsetHZMarketWord at haccepted
    rw [pureCircuitToThresholdWord_on_canonical C hC] at haccepted
    exact haccepted
  have hthreshold : thresholdWordRelation
      (thresholdGraphBits G)
      (offsetHZToThresholdAnswerWord s
        (thresholdGraphBits G, hzAnswerWord)) :=
    offsetHZToThresholdAnswerWord_sound s G hG ζ hzAnswerWord
      hmarket hlocal
  have hcircuit : C.IsSolutionWord
      (thresholdToPureCircuitAnswerWord
        (pureCircuitBits C,
          offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, hzAnswerWord))) := by
    apply thresholdToPureCircuitAnswerWord_sound C hpositive hC
      (offsetHZToThresholdAnswerWord s
        (thresholdGraphBits G, hzAnswerWord))
    simpa only [pureCircuitToThresholdWord_on_canonical C hC] using
      hthreshold
  simpa only [offsetHZToPureCircuitAnswerWord,
    pureCircuitToThresholdWord_on_canonical C hC] using hcircuit

/-- Polynomial output-bit bound on every circuit word, including malformed
ones. This is an output-size theorem, not yet a machine-time theorem. -/
theorem pureCircuitWordToOffsetHZMarketWord_length_le_polynomial_total
    (s : ThresholdMarketScale) (circuitWord : List Bool) :
    let L := circuitWord.length
    let B := s.perVertexBuyerBound
    let Q := 12 * L + 1 + (6 * L) * (6 * L)
    (pureCircuitWordToOffsetHZMarketWord s circuitWord).length ≤
      4 * (Q * B) + 2 +
        ((Q * B) * (Q * B)) *
          threeValueEntryBitBudget := by
  dsimp only
  let L := circuitWord.length
  let B := s.perVertexBuyerBound
  let Q := 12 * L + 1 + (6 * L) * (6 * L)
  let graphWord := pureCircuitToThresholdWord circuitWord
  have hgraph : graphWord.length ≤ Q :=
    pureCircuitToThresholdWord_length_le_quadratic_total circuitWord
  have hmarket :=
    thresholdGraphWordToOffsetHZMarketWord_length_le_quadratic_total
      s graphWord
  have hB : graphWord.length * B ≤ Q * B :=
    Nat.mul_le_mul_right B hgraph
  have hsq :
      (graphWord.length * B) * (graphWord.length * B) ≤
        (Q * B) * (Q * B) := Nat.mul_le_mul hB hB
  have hsqCost :
      ((graphWord.length * B) * (graphWord.length * B)) *
          threeValueEntryBitBudget ≤
        ((Q * B) * (Q * B)) * threeValueEntryBitBudget :=
    Nat.mul_le_mul_right _ hsq
  change (thresholdGraphWordToOffsetHZMarketWord s graphWord).length ≤
    4*(Q*B)+2+(Q*B)*(Q*B)*threeValueEntryBitBudget
  change (thresholdGraphWordToOffsetHZMarketWord s graphWord).length ≤
    4*(graphWord.length*B)+2+(graphWord.length*B)*(graphWord.length*B)*threeValueEntryBitBudget at hmarket
  omega

end FairDivision.FE.Hardness
