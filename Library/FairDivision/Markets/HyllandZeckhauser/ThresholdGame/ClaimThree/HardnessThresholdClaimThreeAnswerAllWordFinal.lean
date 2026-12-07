import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreePhysicalFinal
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZDecoderExactArrayWordBridge

/-!
# The fixed-scale FE answer machine on every Boolean answer word

The graph-to-answer RAM is a total decoder. Its output is a threshold
answer word; the existing Pure-Circuit answer map consumes that word and
the original source instance. These statements identify the two maps on
every word, including malformed HZ records, without assuming that a
malformed word satisfies the target search relation. The accepted-word
solution theorem is in `HardnessThresholdClaimThreePhysicalFinal`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The physical answer suffix is exactly the threshold component of the
total Pure-Circuit answer map, on accepted and malformed HZ words alike.
This is a machine semantics statement, with no target-relation premise. -/
theorem graphToHZAnswerRAM_totalCircuitMap_fixedScale
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (bits : List Bool) :
    let s := claimThreeReleaseScale
    let G := thresholdGraphOfPureCircuit C
    let hG := thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        ∃ thresholdAnswer : List Bool,
          τ.out = σ.out ++ bitWords thresholdAnswer ∧
          offsetHZToPureCircuitAnswerWord s
            (pureCircuitBits C, bits) =
          thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, thresholdAnswer))
      (s.graphMarketTablesAllowance (n := n + gates * 4) +
        s.hzAnswerInstructionAllowance G bits) := by
  dsimp only
  let s := claimThreeReleaseScale
  let G := thresholdGraphOfPureCircuit C
  let hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
  let answer := offsetHZToThresholdAnswerWord s
    (thresholdGraphBits G, bits)
  have hmap :
      offsetHZToPureCircuitAnswerWord s
        (pureCircuitBits C, bits) =
      thresholdToPureCircuitAnswerWord
        (pureCircuitBits C, answer) := by
    unfold offsetHZToPureCircuitAnswerWord
    rw [pureCircuitToThresholdWord_on_canonical C hC]
  have hspec := s.graphToHZAnswerRAM_polynomial_spec G hG bits
  intro σ hpre
  obtain ⟨τ, hrun, hout⟩ := hspec σ hpre
  exact ⟨τ, hrun, answer, hout, hmap⟩


/-- The same fixed command runs on every answer word. Its output has the
exact total-reduction interpretation, and the circuit solution condition
follows whenever that word is a legal answer to the fixed HZ market.
Putting validity inside the postcondition is the all-answer soundness
form needed by a later `SearchReduction` assembly. -/
theorem graphToHZAnswerRAM_totalSoundCircuitMap_fixedScale
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (bits : List Bool) :
    let s := claimThreeReleaseScale
    let G := thresholdGraphOfPureCircuit C
    let hG := thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        ∃ thresholdAnswer : List Bool,
          τ.out = σ.out ++ bitWords thresholdAnswer ∧
          offsetHZToPureCircuitAnswerWord s
            (pureCircuitBits C, bits) =
            thresholdToPureCircuitAnswerWord
              (pureCircuitBits C, thresholdAnswer) ∧
          (restrictedHZThreeValueWordRelation
              s.claimThreeTargetError
              (pureCircuitWordToOffsetHZMarketWord s
                (pureCircuitBits C)) bits →
            C.IsSolutionWord
              (thresholdToPureCircuitAnswerWord
                (pureCircuitBits C, thresholdAnswer))))
      (s.graphMarketTablesAllowance (n := n + gates * 4) +
        s.hzAnswerInstructionAllowance G bits) := by
  dsimp only
  let s := claimThreeReleaseScale
  let G := thresholdGraphOfPureCircuit C
  let hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
  have hspec :=
    graphToHZAnswerRAM_totalCircuitMap_fixedScale
      C hC hpositive bits
  intro σ hpre
  obtain ⟨τ, hrun, answer, hout, hmap⟩ := hspec σ hpre
  refine ⟨τ, hrun, answer, hout, hmap, ?_⟩
  intro haccepted
  rw [← hmap]
  exact offsetHZToPureCircuitAnswerWord_sound_fixedAccuracy
    C s hC hpositive
    claimThreeReleaseScale_referenceMultiplier bits haccepted

/-- An incomplete or malformed physical HZ price record emits no new
threshold bits. The total Pure-Circuit answer map simultaneously uses
its specified empty threshold-word default. -/
theorem graphToHZAnswerRAM_malformedCircuitMap_fixedScale
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (bits : List Bool)
    (hbad : decodeHZPricesOnly
      (claimThreeReleaseScale.marketSize
        (thresholdGraphOfPureCircuit C)) bits = none) :
    let s := claimThreeReleaseScale
    let G := thresholdGraphOfPureCircuit C
    let hG := thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ∧
        offsetHZToPureCircuitAnswerWord s
          (pureCircuitBits C, bits) =
        thresholdToPureCircuitAnswerWord
          (pureCircuitBits C, []))
      (s.graphMarketTablesAllowance (n := n + gates * 4) +
        s.hzAnswerInstructionAllowance G bits) := by
  dsimp only
  let s := claimThreeReleaseScale
  let G := thresholdGraphOfPureCircuit C
  let hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
  have hscan : s.scanThresholdAnswerOfHZWord G hG bits = none := by
    have hbad' : decodeHZPricesOnly (s.marketSize G) bits = none := hbad
    simp [ThresholdMarketScale.scanThresholdAnswerOfHZWord, hbad']
  have hdefault :
      offsetHZToThresholdAnswerWord s
        (thresholdGraphBits G, bits) = [] := by
    simpa [hscan] using
      s.offsetHZToThresholdAnswerWord_eq_scan G hG bits
  have hmap :
      offsetHZToPureCircuitAnswerWord s
        (pureCircuitBits C, bits) =
      thresholdToPureCircuitAnswerWord
        (pureCircuitBits C, []) := by
    unfold offsetHZToPureCircuitAnswerWord
    rw [pureCircuitToThresholdWord_on_canonical C hC, hdefault]
  have hspec := s.graphToHZAnswerRAM_malformed_spec G hG bits hbad
  intro σ hpre
  obtain ⟨τ, hrun, hout⟩ := hspec σ hpre
  exact ⟨τ, hrun, hout, hmap⟩

end FairDivision.FE.Hardness
