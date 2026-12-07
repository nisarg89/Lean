import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedDecoderPrefixFields
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedUnaryScope
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryRawAppendNumeric
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitComposition
import Mathlib.Tactic

/-!
# Numeric records for original gates appended after the decoder

An original StrongSperner gate is translated by circuit composition,
then embedded unchanged through the boundary extension.  These
pointwise field equalities are the target of the physical source-gate
append loop.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedRawAppendFields

open StrongSpernerRawGateArraysRAM
open StrongSpernerUnaryRawAppendNumeric
open StrongSpernerUnaryThresholdEmbeddingFields
open StrongSpernerUnaryGateNumeric

theorem composeRightGate_numeric
    {ga gb : ℕ} (i : Fin gb) :
    (FairDivision.FE.BoolCircuit.composeRightGate
      (ga := ga) i).val = ga + i.val := by
  simp [FairDivision.FE.BoolCircuit.composeRightGate,
    finSumFinEquiv_apply_right]

/-- Address of the appended original gate in the corrected circuit. -/
theorem correctedOriginalGate_address
    {N M gates : ℕ} (i : Fin gates) :
    (unaryCorrectedOldGate (N := N)
      (FairDivision.FE.BoolCircuit.composeRightGate
        (ga := N * unaryDecoderGates M) i)).val =
      N * unaryDecoderGates M + i.val := by
  rw [unaryCorrectedOldGate_numeric,
    composeRightGate_numeric]

/-- Its three fields are the explicit numeric translation of the
original gate's source triple. -/
theorem correctedOriginalGate_fields
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (i : Fin gates) :
    let g := C.circuit.gate i
    let address := unaryCorrectedOldGate (N := N)
      (FairDivision.FE.BoolCircuit.composeRightGate
        (ga := N * unaryDecoderGates M) i)
    (boolKind ((C.unaryCorrectedLabelCircuit hM).gate
      address),
     boolFirstOperand
       ((C.unaryCorrectedLabelCircuit hM).gate
         address),
     boolSecondOperand
       ((C.unaryCorrectedLabelCircuit hM).gate
         address)) =
    (unaryAppendKind (boolKind g),
     unaryAppendFirst hM gates g,
     unaryAppendSecond hM gates g) := by
  dsimp
  let A := parallelUnaryDecoder N M hM
  let old := FairDivision.FE.BoolCircuit.composeRightGate
    (ga := N * unaryDecoderGates M) i
  have hCorrected := C.unaryCorrected_old_gate hM old
  have hCorrectedFields := congrArg
    (fun g : FairDivision.FE.BoolGate (N * M) (C.unaryRawGates + N * 4) =>
      (boolKind g, boolFirstOperand g, boolSecondOperand g)) hCorrected
  have hMap := mapRefs_numericFields
    (unaryCorrectedOldGate (N := N))
    (fun r => unaryCorrectedOldGate_numeric (N := N) r)
    ((C.unaryRawLabelCircuit hM).gate old)
  have hCompose :
      (C.unaryRawLabelCircuit hM).gate old =
        FairDivision.FE.BoolCircuit.composeRightOperation
          A C.circuit (C.circuit.gate i) := by
    simpa [StrongSpernerCircuit.unaryRawLabelCircuit,
      A, old] using
      (FairDivision.FE.BoolCircuit.compose_right_gate
        A C.circuit i)
  have hComposeFields := congrArg
    (fun g : FairDivision.FE.BoolGate (N * M) (N * unaryDecoderGates M + gates) =>
      (boolKind g, boolFirstOperand g, boolSecondOperand g)) hCompose
  obtain ⟨hFirst, hSecond⟩ :=
    unaryAppendOperands_eq C hM i
  exact hCorrectedFields.trans
    (hMap.trans
      (hComposeFields.trans
        (Prod.mk_inj.mpr
          ⟨unaryAppendKind_eq C hM i,
            Prod.mk_inj.mpr ⟨hFirst,
              hSecond⟩⟩)))

end StrongSpernerCorrectedRawAppendFields
end FairDivision.FE.Hardness
