import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZDecoderExactArrayWordBridge

/-!
# Physical HZ answer decoding reaches the Pure-Circuit solution map

On a canonical well-formed source circuit, the graph-to-answer RAM emits
an exact threshold answer word.  The already defined total semantic
answer map then decodes that word to a solution of the original
Pure-Circuit instance.  The manuscript's local market price implication
remains an explicit premise.  Source staged under the no-build instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

/-- Final answer-side semantic connection for the concrete FE Section 4
machine, at every accepted restricted-HZ answer word. -/
theorem graphToHZAnswerRAM_pureCircuit_solution_spec
    {n gates : ℕ} (s : ThresholdMarketScale)
    (C : PureCircuit n gates) (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4)
    (ζ : ℚ) (bits : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation ζ
      (pureCircuitWordToOffsetHZMarketWord s
        (pureCircuitBits C)) bits)
    (hlocal :
      let G := thresholdGraphOfPureCircuit C
      let hG := thresholdGraphOfPureCircuit_isAdmissible
        C hpositive hC
      ∀ (x : Fin (s.marketSize G) →
          Fin (s.marketSize G) → ℚ)
        (p : Fin (s.marketSize G) → ℚ),
        IsRestrictedApproxHZRational (ζ : ℝ)
          (s.marketValueFin G hG) x p →
        ∀ v : Fin (n + gates * 4),
          s.LocalThresholdImplications G hG
            (thresholdTolerance : ℝ)
            (fun g => (p g : ℝ)) v) :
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
  dsimp only
  let G := thresholdGraphOfPureCircuit C
  let hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
  have hmarket : restrictedHZThreeValueWordRelation ζ
      (thresholdGraphWordToOffsetHZMarketWord s
        (thresholdGraphBits G)) bits := by
    unfold pureCircuitWordToOffsetHZMarketWord at haccepted
    rw [pureCircuitToThresholdWord_on_canonical C hC] at haccepted
    exact haccepted
  have hthreshold := s.graphToHZAnswerRAM_solution_spec
    G hG bits ζ hmarket hlocal
  intro σ hpre
  obtain ⟨τ, hrun, answer, hout, hrel⟩ :=
    hthreshold σ hpre
  have hrel' : thresholdWordRelation
      (pureCircuitToThresholdWord (pureCircuitBits C))
      answer := by
    simpa only [pureCircuitToThresholdWord_on_canonical C hC]
      using hrel
  have hsolution : C.IsSolutionWord
      (thresholdToPureCircuitAnswerWord
        (pureCircuitBits C, answer)) :=
    thresholdToPureCircuitAnswerWord_sound
      C hpositive hC answer hrel'
  exact ⟨τ, hrun, answer, hout, hsolution⟩

end FairDivision.FE.Hardness
