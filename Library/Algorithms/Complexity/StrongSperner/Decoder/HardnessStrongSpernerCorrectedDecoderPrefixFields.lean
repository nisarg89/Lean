import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdEmbeddingFields
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedUnaryCircuit
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelUnaryDecoder
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitComposition
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Mathlib.Tactic

/-!
# Numeric embedding of the parallel decoder into the corrected label

The first `N * unaryDecoderGates M` records of the corrected unary
label circuit are exactly the coordinate-parallel decoder records.
Both successive typed prefix maps preserve ordinal values. This is
the semantic bridge needed by a physical decoder-to-label copier.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedDecoderPrefixFields

open StrongSpernerUnaryThresholdEmbeddingFields
open StrongSpernerRawGateArraysRAM
open StrongSpernerUnaryGateNumeric

theorem composeLeftGate_numeric
    {ga gb : ℕ} (i : Fin ga) :
    (FairDivision.FE.BoolCircuit.composeLeftGate
      (gb := gb) i).val = i.val := by
  simp [FairDivision.FE.BoolCircuit.composeLeftGate,
    finSumFinEquiv_apply_left]

/-- A parallel-decoder gate keeps its exact numeric record when it is
embedded through both the raw-label composition and the four-gate
boundary extension. -/
theorem correctedParallelDecoder_fields
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (i : Fin (N * unaryDecoderGates M)) :
    let P := parallelUnaryDecoder N M hM
    let j := unaryCorrectedOldGate (N := N)
      (FairDivision.FE.BoolCircuit.composeLeftGate
        (gb := gates) i)
    (boolKind ((C.unaryCorrectedLabelCircuit hM).gate j),
     boolFirstOperand
       ((C.unaryCorrectedLabelCircuit hM).gate j),
     boolSecondOperand
       ((C.unaryCorrectedLabelCircuit hM).gate j)) =
    (boolKind (P.gate i),
     boolFirstOperand (P.gate i),
     boolSecondOperand (P.gate i)) := by
  dsimp
  let P := parallelUnaryDecoder N M hM
  let old := FairDivision.FE.BoolCircuit.composeLeftGate
    (gb := gates) i
  let j := unaryCorrectedOldGate (N := N) old
  have hCorrected :
      (C.unaryCorrectedLabelCircuit hM).gate j =
        ((C.unaryRawLabelCircuit hM).gate old).mapRefs
          (unaryCorrectedOldGate (N := N)) := by
    have hCode :
        (unaryCorrectedGateCode C.unaryRawGates N).symm j =
          Sum.inl old := by
      exact (unaryCorrectedGateCode C.unaryRawGates N).symm_apply_apply
        (Sum.inl old)
    simp only [StrongSpernerCircuit.unaryCorrectedLabelCircuit, hCode]
    rfl
  rw [hCorrected]
  have hFirst := mapRefs_numericFields
    (unaryCorrectedOldGate (N := N))
    (fun r => unaryCorrectedOldGate_numeric (N := N) r)
    ((C.unaryRawLabelCircuit hM).gate old)
  have hCompose :
      (C.unaryRawLabelCircuit hM).gate old =
        (P.gate i).mapRefs
          (FairDivision.FE.BoolCircuit.composeLeftGate
            (gb := gates)) := by
    simpa [StrongSpernerCircuit.unaryRawLabelCircuit,
      P, old] using
      (FairDivision.FE.BoolCircuit.compose_left_gate
        P C.circuit i)
  rw [hCompose] at hFirst
  rw [hCompose]
  exact hFirst.trans
    (mapRefs_numericFields
      (FairDivision.FE.BoolCircuit.composeLeftGate
        (gb := gates))
      (fun r => composeLeftGate_numeric r)
      (P.gate i))

/-- The source and destination gate ordinals at this prefix position
are both the ordinary zero-based index `i`. -/
theorem correctedParallelDecoder_address
    {N M gates : ℕ}
    (i : Fin (N * unaryDecoderGates M)) :
    (unaryCorrectedOldGate (N := N)
      (FairDivision.FE.BoolCircuit.composeLeftGate
        (gb := gates) i)).val = i.val := by
  rw [unaryCorrectedOldGate_numeric (N := N),
    composeLeftGate_numeric]

end StrongSpernerCorrectedDecoderPrefixFields
end FairDivision.FE.Hardness
