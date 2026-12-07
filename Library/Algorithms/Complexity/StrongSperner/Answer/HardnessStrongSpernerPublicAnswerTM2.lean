import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerPairFrameTM2
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerTM2
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBooleanToNumericTM2
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition

/-!
# Total public Boolean machine for the manuscript StrongSperner answer

The established public pair codec is preserved. Four actual finite machines
are composed: literal Boolean input conversion, physical source/assignment
framing, initialized answer extraction, and literal Boolean output decoding.
The shared polynomial clock gives a total Boolean function agreeing with the
manuscript's deterministic first-sign answer for every satisfying restricted
assignment.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPublicAnswerTM2

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM StrongSpernerUnaryInputCodec
open StrongSpernerAnswerTM2
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.TM2HeterogeneousComposition
open FairDivision.Optimization.FiniteTM2Totalization

/-- The ordinary public pair contains the original succinct source and
one complete restricted Pure-Circuit assignment word. -/
def publicPair (j : Job) : List Bool × List Bool :=
  (strongSpernerCircuitBits j.source.circuit,
    pureAssignmentBits _ j.value)

def inputBits (j : Job) : List Bool := offsetHZAnswerPairBits (publicPair j)

def outputBits (j : Job) : List Bool :=
  j.source.circuit.restrictedPaperFirstSignWordFin j.source.positive j.source.side j.value

def pairNumericEncoding (j : Job) : List Symbol :=
  encode (StrongSpernerAnswerPairFrameRAM.inputWords (publicPair j))

/-- The new physical packer writes exactly the initialized answer
program's logical tape, including both ordinary natural length cells. -/
theorem framedPair_eq_input (j : Job) :
    StrongSpernerAnswerPairFrameRAM.outputWords (publicPair j) = raw j := by
  simp only [StrongSpernerAnswerPairFrameRAM.outputWords, publicPair,
    raw, StrongSpernerInitialAnswerRAM.inputWords, List.cons_append]

noncomputable section

/-- The existing literal input converter, restricted to the same promised
source/assignment domain as the exact initialized answer computer. -/
def inputComputer : FiniteComputer inputBits pairNumericEncoding (id : Job → Job) where
  toTM2ComputableInPolyTime := {
    tm := HZBooleanToNumericTM2.booleanToNumericTM2.tm
    inputAlphabet := HZBooleanToNumericTM2.booleanToNumericTM2.inputAlphabet
    outputAlphabet := HZBooleanToNumericTM2.booleanToNumericTM2.outputAlphabet
    time := HZBooleanToNumericTM2.booleanToNumericTM2.time
    outputsFun := fun j => by
      simpa [pairNumericEncoding, inputBits, StrongSpernerAnswerPairFrameRAM.inputWords]
        using HZBooleanToNumericTM2.booleanToNumericTM2.outputsFun (inputBits j) }
  workingAlphabetFinite := by
    intro k
    change Fintype (HZBooleanToNumericTM2.Alphabet k)
    cases k <;> infer_instance

/-- Retain the actual pair packer's finite alphabets when changing its
index from arbitrary word pairs to canonical source/assignment jobs. -/
def frameComputer : FiniteComputer pairNumericEncoding inputEncoding (id : Job → Job) := by
  let h := Classical.choice StrongSpernerAnswerPairFrameTM2.finitePolytime
  refine {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    workingAlphabetFinite := h.workingAlphabetFinite
    outputsFun := ?_ }
  intro j
  simpa [pairNumericEncoding, inputEncoding, ← framedPair_eq_input j] using
    h.outputsFun (publicPair j)

/-- The output decoder is the shared finite-state transducer which
removes the natural zero/one spelling and returns the literal bits. -/
def outputComputer : FiniteComputer outputEncoding outputBits (id : Job → Job) := by
  let h := Classical.choice
    FairDivision.Optimization.BooleanWordCodecsTM2.decodeNaturalBits_finitePolytime
  refine {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    workingAlphabetFinite := h.workingAlphabetFinite
    outputsFun := ?_ }
  intro j
  have hDecode : FairDivision.Optimization.BooleanWordCodecsTM2.decodeNaturalBits
      (outputEncoding j) = outputBits j := by
    have hCell : bitWord = fun b : Bool => if b then 1 else 0 := by
      funext b
      cases b <;> rfl
    change FairDivision.Optimization.BooleanWordCodecsTM2.decodeNaturalBits
      (encode (bitWords (outputBits j))) = outputBits j
    simpa only [bitWords, hCell,
      FairDivision.Optimization.BooleanWordCodecsTM2.naturalBits] using
      FairDivision.Optimization.BooleanWordCodecsTM2.decodeNaturalBits_encode (outputBits j)
  simpa [hDecode] using h.outputsFun (outputEncoding j)

/-- One fixed finite machine implements the complete public answer
transformation, with the actual initialized zero-memory extractor. -/
def canonicalComputer : FiniteComputer inputBits outputBits (id : Job → Job) := by
  let framing := composeFinite inputComputer frameComputer
  let answer := Classical.choice StrongSpernerAnswerTM2.finitePolytime
  let extracted := composeFinite framing answer
  let complete := composeFinite extracted outputComputer
  simpa [Function.comp_def, id] using complete

/-- The all-word extension includes malformed source and assignment words.
Its agreement domain includes every valid answer, rather than one chosen
restricted assignment for each source. -/
def answerBits : List Bool → List Bool := total canonicalComputer

theorem answerBits_finitePolytime : FinitePolytime
    (id : List Bool → List Bool) (id : List Bool → List Bool) answerBits :=
  total_finitePolytime canonicalComputer

/-- Exact public Boolean agreement with the manuscript's first-sign map. -/
theorem answerBits_on_valid (j : Job) :
    answerBits (offsetHZAnswerPairBits (publicPair j)) = outputBits j :=
  total_agreement canonicalComputer j

/-- The physical public answer writer produces a genuine fixed-size
StrongSperner solution from every satisfying restricted assignment. -/
theorem answerBits_on_valid_sound (j : Job) :
    (j.source.circuit.promisedLabel j.source.side).IsTwoSignAnswerWord
      (answerBits (offsetHZAnswerPairBits (publicPair j))) := by
  rw [answerBits_on_valid]
  exact j.source.circuit.restrictedPaperFirstSignWordFin_sound
    j.source.positive j.source.side j.value j.solution

/-- Actual finite all-word witness used by the upstream canonical FP leaf. -/
def computer : FiniteComputer (id : List Bool → List Bool)
    (id : List Bool → List Bool) answerBits := Classical.choice answerBits_finitePolytime

end

end StrongSpernerPublicAnswerTM2
end FairDivision.FE.Hardness
