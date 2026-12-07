import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderScope
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryGateNumeric
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Mathlib.Tactic

/-!
# Exact numeric fields of the threshold prefix inside the decoder

The decoder's first region has the same numeric gate records as the
standalone unary threshold circuit.  Only typed gate references are
embedded; their ordinal values are unchanged.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdEmbeddingFields

open StrongSpernerRawGateArraysRAM
open StrongSpernerUnaryGateNumeric

theorem mapRefs_numericFields
    {inputs sourceGates targetGates : ℕ}
    (f : Fin sourceGates → Fin targetGates)
    (hf : ∀ i, (f i).val = i.val)
    (g : FairDivision.FE.BoolGate inputs sourceGates) :
    (boolKind (g.mapRefs f),
     boolFirstOperand (g.mapRefs f),
     boolSecondOperand (g.mapRefs f)) =
      (boolKind g,
       boolFirstOperand g,
       boolSecondOperand g) := by
  cases g with
  | input i => simp [FairDivision.FE.BoolGate.mapRefs,
      boolKind, boolFirstOperand,
      boolSecondOperand]
  | constant b => cases b <;>
      simp [FairDivision.FE.BoolGate.mapRefs,
        boolKind, boolFirstOperand,
        boolSecondOperand]
  | negate i => simp [FairDivision.FE.BoolGate.mapRefs,
      boolKind, boolFirstOperand,
      boolSecondOperand, hf i]
  | conj i j => simp [FairDivision.FE.BoolGate.mapRefs,
      boolKind, boolFirstOperand,
      boolSecondOperand, hf i, hf j]
  | disj i j => simp [FairDivision.FE.BoolGate.mapRefs,
      boolKind, boolFirstOperand,
      boolSecondOperand, hf i, hf j]
  | exclusiveOr i j => simp
      [FairDivision.FE.BoolGate.mapRefs,
       boolKind, boolFirstOperand,
       boolSecondOperand, hf i, hf j]

theorem unaryDecoderThreshold_fields
    {M : ℕ} (hM : 2 ≤ M)
    (g : Fin (unaryDecoderThresholdGates M)) :
    (boolKind ((unaryDecoderCircuit M hM).gate
      (unaryDecoderThresholdGate g)),
     boolFirstOperand
       ((unaryDecoderCircuit M hM).gate
         (unaryDecoderThresholdGate g)),
     boolSecondOperand
       ((unaryDecoderCircuit M hM).gate
         (unaryDecoderThresholdGate g))) =
    (boolKind ((unaryThresholdCircuit M).gate g),
     boolFirstOperand
       ((unaryThresholdCircuit M).gate g),
     boolSecondOperand
       ((unaryThresholdCircuit M).gate g)) := by
  rw [unaryDecoder_threshold_gate hM g]
  exact mapRefs_numericFields
    unaryDecoderThresholdGate
    (fun i => unaryDecoderThresholdGate_numeric i)
    ((unaryThresholdCircuit M).gate g)

end StrongSpernerUnaryThresholdEmbeddingFields
end FairDivision.FE.Hardness
