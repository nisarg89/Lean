import Complexitylib.Interop.Mathlib.TM2.FP
import FairDivision.Markets.HyllandZeckhauser.Reduction.HardnessStrongSpernerHZPublicTM2

/-!
# Canonical FP release of the complete manuscript StrongSperner/HZ maps

This leaf uses the existing upstream finite-TM2-to-FP bridge. The two concrete
finite computers, their exact public encodings and the all-answer theorem are
already supplied by `StrongSpernerHZPublicTM2`. No running-time transfer premise
is introduced. The same pinned Complexitylib bridge converts both finite machines
to FP.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.StrongSpernerHZCanonicalFP

open Complexity StrongSpernerUnaryInputCodec StrongSpernerHZPublicTM2

theorem source_mem_FP : marketSourceBits ∈ FP := by
  let computer := sourceComputer
  letI : ∀ k, Fintype (computer.tm.Γ k) := computer.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP computer.toTM2ComputableInPolyTime

theorem answer_mem_FP : answerBits ∈ FP := by
  let computer := answerComputer
  letI : ∀ k, Fintype (computer.tm.Γ k) := computer.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP computer.toTM2ComputableInPolyTime

/-- Actual total source and answer FP functions with soundness for every
accepted target word, using the established public pair convention. -/
theorem strongSperner_to_restrictedHZ_FP :
    ∃ source answer : List Bool → List Bool,
      source ∈ FP ∧ answer ∈ FP ∧
      ∀ {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
        (hN : 0 < N) (hM : 2 ≤ M),
        source (strongSpernerCircuitBits C) = strongSpernerToHZMarketWord C hN hM ∧
        ∀ targetAnswer : List Bool,
          restrictedHZThreeValueWordRelation claimThreeReleaseScale.claimThreeTargetError
            (source (strongSpernerCircuitBits C)) targetAnswer →
          (C.promisedLabel hM).IsTwoSignAnswerWord
            (answer (offsetHZAnswerPairBits (strongSpernerCircuitBits C, targetAnswer))) := by
  exact ⟨marketSourceBits, answerBits, source_mem_FP, answer_mem_FP,
    fun C hN hM => ⟨source_on_canonical C hN hM, every_target_answer_sound C hN hM⟩⟩

end FairDivision.FE.Hardness.StrongSpernerHZCanonicalFP
