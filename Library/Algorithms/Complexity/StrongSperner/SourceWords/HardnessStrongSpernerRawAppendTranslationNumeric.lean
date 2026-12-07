import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawAppendFieldsRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedRawAppendFields
import Mathlib.Tactic

/-!
# Typed numeric contract for the physical original-gate translator

The fixed translator's input-map lookup and noninput reference shift
produce exactly the record of circuit composition followed by the
boundary-prefix embedding.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawAppendTranslationNumeric

open StrongSpernerRawGateArraysRAM
open StrongSpernerUnaryRawAppendNumeric
open StrongSpernerParallelNumericGateArrays
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerCorrectedRawAppendFields

/-- The physical mapped address is relevant only for input gates. -/
def mappedOriginalInput
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin gates) : ℕ :=
  match C.circuit.gate i with
  | .input j => unaryParallelOutputAddress N M j
  | _ => 0

theorem mappedOriginalInput_bounded
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (i : Fin gates)
    (hB : 0 < B)
    (hNDecoder : N * unaryDecoderGates M < B) :
    mappedOriginalInput C i < B := by
  cases hg : C.circuit.gate i with
  | input j =>
      simp only [mappedOriginalInput, hg]
      rw [unaryParallelOutputAddress_eq N M hM]
      exact ((parallelUnaryDecoder N M hM).output j).isLt.trans
        hNDecoder
  | constant b => cases b <;> simp [mappedOriginalInput, hg, hB]
  | negate j => simp [mappedOriginalInput, hg, hB]
  | conj j k => simp [mappedOriginalInput, hg, hB]
  | disj j k => simp [mappedOriginalInput, hg, hB]
  | exclusiveOr j k => simp [mappedOriginalInput, hg, hB]

theorem mappedOriginalInput_cell
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin gates)
    (hkind : boolKind (C.circuit.gate i) = 0) :
    (decoderOutputWords N M)[boolFirstOperand (C.circuit.gate i)]? =
        some (mappedOriginalInput C i) := by
  cases hg : C.circuit.gate i with
  | input j =>
      simp [mappedOriginalInput,
        decoderOutputWords,
        boolFirstOperand, hg]
  | constant b => cases b <;>
      simp [boolKind, hg] at hkind
  | negate j =>
      simp [boolKind, hg] at hkind
  | conj j k =>
      simp [boolKind, hg] at hkind
  | disj j k =>
      simp [boolKind, hg] at hkind
  | exclusiveOr j k =>
      simp [boolKind, hg] at hkind

theorem translatedOriginalTriple
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (i : Fin gates) :
    let g := C.circuit.gate i
    (if boolKind g = 0 then
       (5, mappedOriginalInput C i,
         mappedOriginalInput C i)
     else
       (boolKind g,
        parallelFirstOperand 0
          (N * unaryDecoderGates M) 1
          (boolKind g)
          (boolFirstOperand g),
        parallelSecondOperand
          (N * unaryDecoderGates M) 1
          (boolKind g)
          (boolSecondOperand g))) =
    (unaryAppendKind (boolKind g),
     unaryAppendFirst hM gates g,
     unaryAppendSecond hM gates g) := by
  dsimp
  cases hg : C.circuit.gate i with
  | input j =>
      simp [boolKind, boolFirstOperand,
        boolSecondOperand,
        mappedOriginalInput,
        unaryAppendKind,
        unaryAppendFirst,
        unaryAppendSecond, hg]
  | constant b =>
      cases b <;>
        simp [boolKind, boolFirstOperand,
          boolSecondOperand,
          unaryAppendKind,
          unaryAppendFirst,
          unaryAppendSecond,
          parallelFirstOperand,
          parallelSecondOperand, hg, Nat.add_comm]
  | negate j =>
      simp [boolKind, boolFirstOperand,
        boolSecondOperand,
        unaryAppendKind,
        unaryAppendFirst,
        unaryAppendSecond,
        parallelFirstOperand,
        parallelSecondOperand, hg, Nat.add_comm]
  | conj j k =>
      simp [boolKind, boolFirstOperand,
        boolSecondOperand,
        unaryAppendKind,
        unaryAppendFirst,
        unaryAppendSecond,
        parallelFirstOperand,
        parallelSecondOperand, hg, Nat.add_comm]
  | disj j k =>
      simp [boolKind, boolFirstOperand,
        boolSecondOperand,
        unaryAppendKind,
        unaryAppendFirst,
        unaryAppendSecond,
        parallelFirstOperand,
        parallelSecondOperand, hg, Nat.add_comm]
  | exclusiveOr j k =>
      simp [boolKind, boolFirstOperand,
        boolSecondOperand,
        unaryAppendKind,
        unaryAppendFirst,
        unaryAppendSecond,
        parallelFirstOperand,
        parallelSecondOperand, hg, Nat.add_comm]

end StrongSpernerRawAppendTranslationNumeric
end FairDivision.FE.Hardness
