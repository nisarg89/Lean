import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeAnswerRuntimePolynomial
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetAdmissible
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZDecoderExactArrayWordBridge
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeFixedParameters

/-!
# Exact physical answer output at the fixed FE hardness scale

The prior answer machine theorem states that some emitted threshold word
solves the source circuit. This theorem additionally identifies the
emitted word with the total semantic word reduction on every accepted HZ
answer. The same command and instruction allowance handle malformed
words through the all-word graph-answer theorem.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open MarketLocalCountExpr

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The fixed physical answer program has the exact semantic output
suffix, and that suffix decodes to a Pure-Circuit solution on every
accepted HZ answer word. -/
theorem graphToHZAnswerRAM_exactReduction_fixedScale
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
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)) ∧
        C.IsSolutionWord
          (offsetHZToPureCircuitAnswerWord s
            (pureCircuitBits C, bits)))
      (s.graphMarketTablesAllowance (n := n + gates * 4) +
        s.hzAnswerInstructionAllowance G bits) := by
  dsimp only
  let s := claimThreeReleaseScale
  let G := thresholdGraphOfPureCircuit C
  let hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible C hpositive hC
  have hword := offsetHZToPureCircuitAnswerWord_sound_fixedAccuracy
    C s hC hpositive
    claimThreeReleaseScale_referenceMultiplier bits haccepted
  have hrun := s.graphToHZAnswerRAM_polynomial_spec G hG bits
  intro σ hpre
  obtain ⟨τ, hsteps, hout⟩ := hrun σ hpre
  exact ⟨τ, hsteps, hout, hword⟩

/-- The fixed physical answer program's actual instruction allowance is
bounded by the displayed polynomial; no FP claim about a circuit-word
front end is inferred from this local machine theorem. -/
theorem graphToHZAnswerRAM_exactReduction_cost_fixedScale
    (hC : C.WellFormed) (hpositive : 0 < n + gates * 4)
    (bits : List Bool) :
    let s := claimThreeReleaseScale
    let G := thresholdGraphOfPureCircuit C
    let hG := thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
    s.graphMarketTablesAllowance (n := n + gates * 4) +
      s.hzAnswerInstructionAllowance G bits ≤
    (1000 * (n + gates * 4 + 1) * (n + gates * 4 + 1) +
      (buyerCountExpr s).size * (n + gates * 4 + 1) +
      (goodCountExpr s).size * (n + gates * 4 + 1)) +
    (500 * (bits.length + 1) +
      500 * (s.marketSize G * s.marketSize G +
        s.marketSize G + 1) +
      5000 * (n + gates * 4 + 1) *
        (Nat.size (s.hzAnswerMachineHeight bits) + 1)) := by
  exact claimThreeReleaseScale.graphToHZAnswerRAM_allowance_polynomial
    (thresholdGraphOfPureCircuit C) bits

end FairDivision.FE.Hardness
