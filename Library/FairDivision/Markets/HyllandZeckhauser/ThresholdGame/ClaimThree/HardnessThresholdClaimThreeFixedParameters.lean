import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeWordClosure

/-!
# Fixed rational accuracy for the FE Section 4 word reduction

The source accuracy parameter is chosen once, independently of an input
circuit. The HZ search error is a positive rational with exactly the
quadratic scale required by the mathematical price proof. The error's
bit length is bounded by the fixed market scale, so this choice does not
create an instance-dependent advice string.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

namespace ThresholdMarketScale

/-- A freely shrunk fixed source accuracy coefficient. -/
def claimThreeFixedAccuracy : ℚ := 1 / 1000000000000

/-- The rational HZ target error at the manuscript's quadratic scale. -/
def claimThreeTargetError (s : ThresholdMarketScale) : ℚ :=
  claimThreeFixedAccuracy / (12 * (s.k : ℚ)) ^ 2

/-- The selected HZ error is positive and meets the precise real
accuracy condition used by Claim 1 through Claim 3. -/
theorem claimThreeTargetError_accuracy (s : ThresholdMarketScale) :
    0 < s.claimThreeTargetError ∧
    (claimThreeFixedAccuracy : ℝ) ≤ 1 / 1000000000000 ∧
    (s.claimThreeTargetError : ℝ) ≤
      (claimThreeFixedAccuracy : ℝ) /
        (12 * (s.k : ℝ)) ^ 2 := by
  have hkq : (0 : ℚ) < (s.k : ℚ) := by
    exact_mod_cast (lt_of_lt_of_le
      (by decide : 0 < 28032) s.k_lower)
  constructor
  · unfold claimThreeTargetError claimThreeFixedAccuracy
    positivity
  constructor
  · norm_num [claimThreeFixedAccuracy]
  · unfold claimThreeTargetError
    simp only [Rat.cast_div, Rat.cast_pow,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    exact le_refl _

end ThresholdMarketScale

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The all-answer Boolean search reduction with a single fixed rational
HZ target error. -/
theorem offsetHZToPureCircuitAnswerWord_sound_fixedAccuracy
    (s : ThresholdMarketScale)
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (hr : 1000 ≤ s.r)
    (hzAnswerWord : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation
      s.claimThreeTargetError
      (pureCircuitWordToOffsetHZMarketWord s (pureCircuitBits C))
      hzAnswerWord) :
    C.IsSolutionWord
      (offsetHZToPureCircuitAnswerWord s
        (pureCircuitBits C, hzAnswerWord)) := by
  obtain ⟨hζ, he, haccuracy⟩ := s.claimThreeTargetError_accuracy
  exact offsetHZToPureCircuitAnswerWord_sound_sourceAccuracy
    C s hC hpositive hr
    (ThresholdMarketScale.claimThreeFixedAccuracy : ℝ)
    he s.claimThreeTargetError hζ haccuracy
    hzAnswerWord haccepted

/-- The same fixed-error answer theorem at the physical graph-answer RAM
interface, with its explicit instruction allowance and exact output word. -/
theorem graphToHZAnswerRAM_pureCircuit_solution_fixedAccuracy
    (s : ThresholdMarketScale)
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (hr : 1000 ≤ s.r)
    (bits : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation
      s.claimThreeTargetError
      (pureCircuitWordToOffsetHZMarketWord s
        (pureCircuitBits C)) bits) :
    let G := thresholdGraphOfPureCircuit C
    let hG := thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        ∃ answer : List Bool,
          τ.out = σ.out ++ bitWords answer ∧
          C.IsSolutionWord
            (thresholdToPureCircuitAnswerWord
              (pureCircuitBits C, answer)))
      (s.graphMarketTablesAllowance (n := n + gates * 4) +
        s.hzAnswerInstructionAllowance G bits) := by
  obtain ⟨hζ, he, haccuracy⟩ := s.claimThreeTargetError_accuracy
  exact graphToHZAnswerRAM_pureCircuit_solution_sourceAccuracy
    C s hC hpositive hr
    (ThresholdMarketScale.claimThreeFixedAccuracy : ℝ)
    he s.claimThreeTargetError hζ haccuracy
    bits haccepted

/-- The fixed-scale instance map has the already established polynomial
output-size bound on every source bit word, including malformed words. -/
theorem pureCircuit_offsetHZ_instanceWord_length_fixedScale
    (circuitWord : List Bool) :
    let L := circuitWord.length
    let B := claimThreeReleaseScale.perVertexBuyerBound
    let Q := 12 * L + 1 + (6 * L) * (6 * L)
    (pureCircuitWordToOffsetHZMarketWord
      claimThreeReleaseScale circuitWord).length ≤
      4 * (Q * B) + 2 +
        ((Q * B) * (Q * B)) * threeValueEntryBitBudget := by
  exact pureCircuitWordToOffsetHZMarketWord_length_le_polynomial_total
    claimThreeReleaseScale circuitWord

/-- At the same fixed market scale, the physical graph-answer RAM emits
an answer that the total source-circuit decoder accepts, with the exact
instruction allowance inherited from its parser and vertex scan. -/
theorem graphToHZAnswerRAM_pureCircuit_solution_fixedScale
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (bits : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (pureCircuitWordToOffsetHZMarketWord
        claimThreeReleaseScale (pureCircuitBits C)) bits) :
    let s := claimThreeReleaseScale
    let G := thresholdGraphOfPureCircuit C
    let hG := thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        ∃ answer : List Bool,
          τ.out = σ.out ++ bitWords answer ∧
          C.IsSolutionWord
            (thresholdToPureCircuitAnswerWord
              (pureCircuitBits C, answer)))
      (s.graphMarketTablesAllowance (n := n + gates * 4) +
        s.hzAnswerInstructionAllowance G bits) := by
  exact graphToHZAnswerRAM_pureCircuit_solution_fixedAccuracy
    C claimThreeReleaseScale hC hpositive
    claimThreeReleaseScale_referenceMultiplier bits haccepted

end FairDivision.FE.Hardness
