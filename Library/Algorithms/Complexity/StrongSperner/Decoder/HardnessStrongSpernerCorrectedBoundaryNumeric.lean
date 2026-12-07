import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedRawAppendFields
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedUnaryCircuit
import Mathlib.Tactic

/-!
# Exact numeric fields of the four boundary-correction gates

These are the four gates per coordinate appearing after the raw
unary-label prefix.  The formulas expose only arithmetic addresses
needed by a fixed physical descriptor writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedBoundaryNumeric

open StrongSpernerRawGateArraysRAM
open StrongSpernerUnaryGateNumeric

/-- Numeric reference to the exact-count gate for a coordinate. -/
def exactReference (N M count coordinate : ℕ) : ℕ :=
  unaryDecoderGates M * coordinate +
    unaryDecoderThresholdGates M +
    2 * count + 1

/-- Numeric reference to a boundary gate in the same coordinate. -/
def boundaryReference
    (N M gates coordinate slot : ℕ) : ℕ :=
  N * unaryDecoderGates M + gates +
    4 * coordinate + slot

/-- The raw label output is the original circuit output after the
parallel-decoder prefix. -/
theorem unaryRawReference_typed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (coordinate : Fin N) :
    (C.unaryRawRef hM coordinate).val =
      N * unaryDecoderGates M +
        (C.circuit.output coordinate).val := by
  change (unaryCorrectedOldGate (N := N)
    (FairDivision.FE.BoolCircuit.composeRightGate
      (ga := N * unaryDecoderGates M)
      (C.circuit.output coordinate))).val = _
  exact StrongSpernerCorrectedRawAppendFields.correctedOriginalGate_address
    (N := N) (M := M) (C.circuit.output coordinate)

/-- Literal record of a boundary-correction gate. -/
def boundaryTriple
    (N M gates coordinate rawOutput slot : ℕ) :
    ℕ × ℕ × ℕ :=
  if slot = 0 then
    (5, exactReference N M 0 coordinate,
      exactReference N M 1 coordinate)
  else if slot = 1 then
    (3, exactReference N M M coordinate, 0)
  else if slot = 2 then
    (4, rawOutput,
      boundaryReference N M gates coordinate 1)
  else
    (5, boundaryReference N M gates coordinate 0,
      boundaryReference N M gates coordinate 2)

theorem exactReference_typed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (coordinate : Fin N)
    (count : Fin (M + 1)) :
    (C.unaryExactRef coordinate count).val =
      exactReference N M count.val coordinate.val := by
  change (unaryCorrectedOldGate (N := N)
    (FairDivision.FE.BoolCircuit.composeLeftGate
      (gb := gates)
      (finProdFinEquiv
        (coordinate, unaryDecoderExactGate count 1)))).val = _
  rw [unaryCorrectedOldGate_numeric (N := N),
    StrongSpernerCorrectedDecoderPrefixFields.composeLeftGate_numeric,
    parallelUnaryDecoderGate_numeric, unaryDecoderExactGate_numeric]
  have hOne : (1 : Fin 2).val = 1 := rfl
  simp only [exactReference, Nat.add_assoc, hOne]

theorem boundaryReference_typed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (coordinate : Fin N) (slot : Fin 4) :
    (unaryCorrectedBlockGate
      (rawGates := C.unaryRawGates)
      coordinate slot).val =
      boundaryReference N M gates
        coordinate.val slot.val := by
  rw [unaryCorrectedBlockGate_numeric]
  rfl

/-- The fourth-field tuple of every actual correction gate agrees
with its arithmetic record. -/
theorem correctedBoundaryGate_triple
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N) (slot : Fin 4) :
    let Q := C.unaryCorrectedLabelCircuit hM
    let address := unaryCorrectedBlockGate
      (rawGates := C.unaryRawGates)
      coordinate slot
    (boolKind (Q.gate address),
     boolFirstOperand (Q.gate address),
     boolSecondOperand (Q.gate address)) =
      boundaryTriple N M gates coordinate.val
        (C.unaryRawRef hM coordinate).val
        slot.val := by
  dsimp
  have hCode :
      (unaryCorrectedGateCode C.unaryRawGates N).symm
        (unaryCorrectedBlockGate (rawGates := C.unaryRawGates)
          coordinate slot) = Sum.inr (coordinate, slot) := by
    exact (unaryCorrectedGateCode C.unaryRawGates N).symm_apply_apply
      (Sum.inr (coordinate, slot))
  simp only [StrongSpernerCircuit.unaryCorrectedLabelCircuit, hCode]
  by_cases h0 : slot.val = 0
  · have hzero : slot = (0 : Fin 4) := Fin.ext h0
    simp [boundaryTriple, h0, hzero, boolKind,
      boolFirstOperand, boolSecondOperand,
      exactReference_typed C]
  · have hzero : slot ≠ (0 : Fin 4) := by
      intro hz
      exact h0 (congrArg Fin.val hz)
    by_cases h1 : slot.val = 1
    · simp [boundaryTriple, h0, hzero, h1,
        boolKind, boolFirstOperand,
        boolSecondOperand,
        exactReference_typed C]
    · by_cases h2 : slot.val = 2
      · simp [boundaryTriple, h0, hzero, h1, h2,
          boolKind, boolFirstOperand,
          boolSecondOperand,
          boundaryReference_typed C]
      · simp [boundaryTriple, h0, hzero, h1, h2,
          boolKind, boolFirstOperand,
          boolSecondOperand,
          boundaryReference_typed C]

end StrongSpernerCorrectedBoundaryNumeric
end FairDivision.FE.Hardness
