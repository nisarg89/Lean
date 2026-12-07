import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicFieldSource
import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicAnswerFP
import FairDivision.Markets.HyllandZeckhauser.Reduction.HardnessStrongSpernerHZCanonicalFP
import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairFP
import GameTheoryComplexity.PPAD

/-!
# Actual canonical End-of-Line reduction to restricted approximate HZ

This is the fractional-market Section 4 endpoint. It composes the exact
public field source with the manuscript's actual HZ market constructor.
The actual answer machine retains the original EOL word, decodes any
accepted target HZ word to the two-sign StrongSperner witness, and returns
its exclusive retained endpoint. The canonical invalid-source case uses
upstream's exact empty witness. Standard PPAD hardness is imported from
GameTheory's proved consistent-edge End-of-Line development.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineRestrictedHZPublicFP

open Complexity GameTheory.Complexity GameTheory.Complexity.Backend
open EndOfLineCubicalEmbedding StrongSpernerUnaryInputCodec

abbrev Word := List Bool

noncomputable section

def targetError : ℚ := claimThreeReleaseScale.claimThreeTargetError

def sourceBits : Word → Word := StrongSpernerHZPublicTM2.marketSourceBits ∘ PublicFieldSource.sourceBits

def recoveredStrong (z : Word) : Word :=
  StrongSpernerHZPublicTM2.answerBits (PublicAnswerPairFP.withSource PublicFieldSource.sourceBits z)

/-- The same original EOL instance is retained through both actual decoders. -/
def answerBits (z : Word) : Word :=
  PublicAnswerFP.answerBits (pair (pairFst z) (recoveredStrong z))

theorem source_mem_FP : sourceBits ∈ FP :=
  mem_FP_comp PublicFieldSource.source_mem_FP StrongSpernerHZCanonicalFP.source_mem_FP

theorem recoveredStrong_mem_FP : recoveredStrong ∈ FP :=
  mem_FP_comp (PublicAnswerPairFP.withSource_mem_FP PublicFieldSource.source_mem_FP)
    StrongSpernerHZCanonicalFP.answer_mem_FP

theorem answer_mem_FP : answerBits ∈ FP :=
  mem_FP_comp (mem_FP_pair Cobham.fstBlock_mem_FP recoveredStrong_mem_FP) PublicAnswerFP.answer_mem_FP

def answer (v : Fin 2 → Word) : Word := answerBits (pair (v 0) (v 1))

theorem answer_mem_FPn : Cobham.FPn answer := PublicAnswerPairFP.paired_mem_FPn answer_mem_FP

/-- Every produced target is an exact canonical restricted three-value
market. This holds on all original words because the invalid-source
fallback is itself a fixed typed positive-dimensional grid circuit. -/
theorem source_promise (input : Word) :
    ∃ (A : ℕ) (u : Fin A → Fin A → ℚ),
      sourceBits input = FairDivision.FE.rationalInstanceBits u ∧ RestrictedHZThreeValuePromise u := by
  obtain ⟨N,M,gates,C,hN,hM,hSource⟩ := PublicFieldSource.canonical_source input
  obtain ⟨u,hWord,hPromise⟩ := StrongSpernerHZPublicTM2.source_promise C hN hM
  exact ⟨_,u,by simpa [sourceBits, Function.comp_apply, hSource] using hWord,hPromise⟩

/-- Every accepted target word is retained by the actual total answer map. -/
theorem every_answer_sound (input hzAnswer : Word)
    (hTarget : restrictedHZThreeValueWordRelation targetError (sourceBits input) hzAnswer) :
    endOfLineRelation input (answer ![input,hzAnswer]) := by
  by_cases hValid : endOfLineSourceValid input
  · let C := PublicFieldSource.validCircuit input
    have hN : 0 < 3*PublicFieldSource.bits input+1 := by omega
    have hM := PolynomialMesh.sideLength_two_le (PublicFieldSource.bits input)
    have hSource := PublicFieldSource.source_on_valid input hValid
    have hHZ : restrictedHZThreeValueWordRelation targetError
        (StrongSpernerHZPublicTM2.marketSourceBits (strongSpernerCircuitBits C)) hzAnswer := by
      simpa [sourceBits, Function.comp_apply, hSource, C] using hTarget
    have hStrong := StrongSpernerHZPublicTM2.every_target_answer_sound C hN hM hzAnswer hHZ
    have hSign : (C.promisedLabel hM).IsTwoSignAnswerWord (recoveredStrong (pair input hzAnswer)) := by
      simpa [recoveredStrong, PublicAnswerPairFP.withSource, hSource, C] using hStrong
    simpa [answer, answerBits, C, PublicFieldSource.validCircuit, PublicFieldSource.bits,
      PublicAnswerFP.gridSide, PublicAnswerFP.nodeBits] using
      PublicAnswerFP.every_answer_sound input (recoveredStrong (pair input hzAnswer)) hValid hSign
  · simpa [answer, answerBits] using
      PublicAnswerFP.invalid_answer_sound input (recoveredStrong (pair input hzAnswer)) hValid

/-- Actual canonical instance and two-input solution machines, with no
external source-hardness or resource premise. -/
def coreReduction : SearchReduction endOfLineRelation (restrictedHZThreeValueWordRelation targetError) where
  instanceMap := sourceBits
  instanceMap_mem_FP := source_mem_FP
  decode := answer
  decode_mem_FPn := answer_mem_FPn
  sound := every_answer_sound

/-- Every actual reduction output satisfies the public promise. Its
positive gap is fixed before the input; source_promise already holds even
on the invalid-End-of-Line fallback branch. -/
theorem source_valid (input : Word) :
    restrictedHZThreeValueWordValid targetError (sourceBits input) := by
  obtain ⟨A, u, hWord, hPromise⟩ := source_promise input
  rw [hWord]
  apply restrictedHZThreeValueWordValid_canonical targetError
  · exact claimThreeReleaseScale.claimThreeTargetError_accuracy.1
  · exact hPromise

/-- The SAME FP instance and answer maps now target the nonvacuous public
search problem. All generated targets are valid, so dummy answers never
enter the manuscript's recovery proof. -/
def reduction : SearchReduction endOfLineRelation
    (restrictedHZThreeValuePublicRelation targetError) :=
  coreReduction.totalize (valid := restrictedHZThreeValueWordValid targetError) source_valid

@[simp] theorem reduction_instanceMap (input : Word) :
    reduction.instanceMap input = sourceBits input := rfl

set_option maxHeartbeats 1000000 in
@[simp] theorem reduction_decode (v : Fin 2 → Word) :
    reduction.decode v = answer v := by
  simp only [reduction, SearchReduction.totalize, coreReduction]

/-- Every public target answer is processed by the existing actual decoder. -/
theorem public_every_answer_sound (input hzAnswer : Word)
    (hTarget : restrictedHZThreeValuePublicRelation targetError
      (sourceBits input) hzAnswer) :
    endOfLineRelation input (answer ![input, hzAnswer]) := by
  apply every_answer_sound input hzAnswer
  exact (restrictedHZThreeValuePublicRelation_on_valid (source_valid input)).mp hTarget

/-- Restricted approximate HZ is PPAD-hard at the manuscript's fixed
strictly positive rational error, using the totalized public relation. -/
theorem restrictedHZ_PPADHard : PPADHard (restrictedHZThreeValuePublicRelation targetError) := by
  intro R hR
  obtain ⟨upstream⟩ := endOfLineRelation_PPADHard R hR
  exact ⟨upstream.trans reduction⟩

/-- Fractional-market Section 4 statement with the positive fixed gap made
explicit at its public relation. -/
theorem exists_positive_restrictedHZ_gap_PPADHard :
    ∃ ζ : ℚ, 0 < ζ ∧ PPADHard (restrictedHZThreeValuePublicRelation ζ) := by
  exact ⟨targetError, claimThreeReleaseScale.claimThreeTargetError_accuracy.1, restrictedHZ_PPADHard⟩

end

end FairDivision.FE.Hardness.EndOfLineRestrictedHZPublicFP
