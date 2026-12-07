import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockBaseRAM
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArray
import Mathlib.Tactic

/-!
# Arithmetic addresses for the Boolean simulation blocks

The finite sum/product wire code has a simple numeric form. A local
slot wire is `baseWires + 9*gate + slot`. The selected result slot is
a seven-way function of the parsed numeric kind. These equalities
connect the fixed RAM address calculations to the typed paper
circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockNumericAddresses

open StrongSpernerRawGateArraysRAM

theorem boolBlockWireCode_right_val
    (baseWires gates : ℕ)
    (g : Fin gates) (slot : Fin 9) :
    (boolBlockWireCode baseWires gates
      (.inr (g, slot))).val =
        baseWires + 9 * g.val + slot.val := by
  change baseWires + (slot.val + 9 * g.val) =
    baseWires + 9 * g.val + slot.val
  omega

theorem boolBlockGateCode_right_val
    (baseGates gates : ℕ)
    (g : Fin gates) (slot : Fin 9) :
    (boolBlockGateCode baseGates gates
      (.inr (g, slot))).val =
        baseGates + 9 * g.val + slot.val := by
  change baseGates + (slot.val + 9 * g.val) =
    baseGates + 9 * g.val + slot.val
  omega

def resultSlot (kind : ℕ) : ℕ :=
  if kind = 0 then 1
  else if kind = 4 then 6
  else if kind = 5 then 5
  else if kind = 6 then 8
  else 0

theorem resultSlot_lt_nine (kind : ℕ) :
    resultSlot kind < 9 := by
  unfold resultSlot
  split_ifs <;> omega

theorem boolGateBlockOutput_resultSlot
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (out : Fin 9 → Fin wires) :
    boolGateBlockOutput g out =
      out ⟨resultSlot (boolKind g),
        resultSlot_lt_nine _⟩ := by
  cases g with
  | input _ => rfl
  | constant b => cases b <;> rfl
  | negate _ => rfl
  | conj _ _ => rfl
  | disj _ _ => rfl
  | exclusiveOr _ _ => rfl

/-- The address stored in the `block.previousWire` array is computed
from a source gate's numeric kind, with no typed-gate branch in the
physical pass. -/
theorem boolBlockGateWire_numeric
    {inputs outputs gates : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (baseWires : ℕ) (g : Fin gates) :
    (boolBlockGateWire (baseWires := baseWires)
      C g).val =
      baseWires + 9 * g.val +
        resultSlot (boolKind (C.gate g)) := by
  unfold boolBlockGateWire
  rw [boolGateBlockOutput_resultSlot]
  exact boolBlockWireCode_right_val
    baseWires gates g _

/-- A genuinely parsed numeric kind gives the same previous-result
wire address. This is the target for a fixed arithmetic array fill. -/
theorem previousWireAddress_from_raw_kind
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (baseWires : ℕ) (g : Fin gates) :
    baseWires + 9 * g.val +
      resultSlot ((kindWords C)[g.val]'(by simpa [kindWords] using g.isLt)) =
      (boolBlockGateWire (baseWires := baseWires)
        C.circuit g).val := by
  rw [boolBlockGateWire_numeric]
  simp [kindWords]

end StrongSpernerBoolBlockNumericAddresses
end FairDivision.FE.Hardness
