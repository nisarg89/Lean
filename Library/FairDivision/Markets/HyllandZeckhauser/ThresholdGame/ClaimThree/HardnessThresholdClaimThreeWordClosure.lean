import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoConcreteFinal
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZDecoderCircuitOutputBridge

/-!
# Claim 3 mathematical proof at the all-answer word and RAM endpoints

The word reduction's older interface asks for a local implication at the
raw rational price vector. The mathematical market proof normalizes prices
first. Taking role minima twice changes no high-group minimum, so the two
decoders agree exactly. This module bridges those formulations and removes
the former `hlocal` premise from semantic and physical answer soundness.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Group-minimum normalization does not change the threshold coordinate
read from the original price vector. -/
theorem decodeThreshold_groupMinimum_invariant
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n) :
    s.decodeThreshold G hG
      (hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p) v =
    s.decodeThreshold G hG p v := by
  unfold decodeThreshold
  rw [s.highGroupMinimumPrice_equalized_idempotent G hG p v]

/-- The new global market theorem supplies the local implication expected
by the older rational-word decoder, for every rational HZ witness. -/
theorem claimThree_localImplications_of_rationalHZ
    (hr : 1000 ≤ s.r)
    (e : ℝ) (he : e ≤ 1 / 1000000000000)
    (ζ : ℚ) (hζ : 0 < ζ)
    (haccuracy : (ζ : ℝ) ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℚ)
    (p : Fin (s.marketSize G) → ℚ)
    (hHZ : IsRestrictedApproxHZRational (ζ : ℝ)
      (s.marketValueFin G hG) x p) :
    ∀ v : Fin n,
      s.LocalThresholdImplications G hG
        (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v := by
  have hζreal : (0 : ℝ) < (ζ : ℝ) := by exact_mod_cast hζ
  have hsolution := s.thresholdSolution_of_restrictedHZ_sourceAccuracy
    G hG hr e (ζ : ℝ) he hζreal haccuracy
    (fun i g => (x i g : ℝ)) (fun g => (p g : ℝ)) hHZ
  have hdecoder :
      s.decodeThreshold G hG
        (hzGroupMinimumPrice (s.marketGoodGroupTag G hG)
          (fun g => (p g : ℝ))) =
      s.decodeThreshold G hG (fun g => (p g : ℝ)) := by
    funext v
    exact s.decodeThreshold_groupMinimum_invariant G hG
      (fun g => (p g : ℝ)) v
  rw [hdecoder] at hsolution
  intro v
  simpa only [LocalThresholdImplications, thresholdTolerance, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat] using hsolution.2 v

end ThresholdMarketScale

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Every accepted HZ answer word to the actual canonical circuit market
is mapped by the total decoder to a Pure-Circuit solution word. -/
theorem offsetHZToPureCircuitAnswerWord_sound_sourceAccuracy
    (s : ThresholdMarketScale)
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (hr : 1000 ≤ s.r)
    (e : ℝ) (he : e ≤ 1 / 1000000000000)
    (ζ : ℚ) (hζ : 0 < ζ)
    (haccuracy : (ζ : ℝ) ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (hzAnswerWord : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation ζ
      (pureCircuitWordToOffsetHZMarketWord s (pureCircuitBits C))
      hzAnswerWord) :
    C.IsSolutionWord
      (offsetHZToPureCircuitAnswerWord s
        (pureCircuitBits C, hzAnswerWord)) := by
  apply offsetHZToPureCircuitAnswerWord_sound
    C hpositive hC s ζ hzAnswerWord haccepted
  dsimp only
  intro x p hHZ
  exact s.claimThree_localImplications_of_rationalHZ
    (thresholdGraphOfPureCircuit C)
    (thresholdGraphOfPureCircuit_isAdmissible C hpositive hC)
    hr e he ζ hζ haccuracy x p hHZ

/-- The physical graph-answer machine appends a Pure-Circuit solution
word on every accepted HZ answer stream, with the existing explicit RAM
instruction allowance. -/
theorem graphToHZAnswerRAM_pureCircuit_solution_sourceAccuracy
    (s : ThresholdMarketScale)
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (hr : 1000 ≤ s.r)
    (e : ℝ) (he : e ≤ 1 / 1000000000000)
    (ζ : ℚ) (hζ : 0 < ζ)
    (haccuracy : (ζ : ℝ) ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (bits : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation ζ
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
  apply graphToHZAnswerRAM_pureCircuit_solution_spec
    s C hC hpositive ζ bits haccepted
  dsimp only
  intro x p hHZ
  exact s.claimThree_localImplications_of_rationalHZ
    (thresholdGraphOfPureCircuit C)
    (thresholdGraphOfPureCircuit_isAdmissible C hpositive hC)
    hr e he ζ hζ haccuracy x p hHZ

end FairDivision.FE.Hardness
