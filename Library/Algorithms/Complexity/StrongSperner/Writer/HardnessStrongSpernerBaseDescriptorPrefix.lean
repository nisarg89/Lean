import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArray
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Mathlib.Tactic

/-!
# Exact base descriptor prefix in a Boolean-block extension

The six codes of every old free/PURIFY gate are identical at its
original address in the larger circuit. This is the semantic bridge
needed by the physical short-bank-to-full-bank copy.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBaseDescriptorPrefix

open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

/-- Every base wire keeps its numerical address in the Boolean-block
sum embedding. -/
theorem baseWireCode_val
    (baseWires boolGates : ℕ)
    (u : Fin baseWires) :
    (boolBlockWireCode baseWires boolGates
      (.inl u)).val = u.val := by
  simp [boolBlockWireCode]

/-- Every base gate keeps its numerical address in the Boolean-block
sum embedding. -/
theorem baseGateCode_val
    (baseGates boolGates : ℕ)
    (i : Fin baseGates) :
    (boolBlockGateCode baseGates boolGates
      (.inl i)).val = i.val := by
  simp [boolBlockGateCode]

/-- All six numeric descriptor fields survive a wire renaming that
preserves each wire's numerical address. -/
theorem descriptorField_mapWires_val
    {n m : ℕ} (f : DescriptorField)
    (rename : Fin n → Fin m)
    (hval : ∀ u : Fin n,
      (rename u).val = u.val)
    (gate : PureGate n) :
    f.value (gate.mapWires rename) =
      f.value gate := by
  cases f <;> cases gate <;>
    simp [DescriptorField.value,
      PureGate.mapWires, tag0, tag1,
      arity, firstAddress,
      secondAddress, thirdAddress, hval]

/-- The full circuit's descriptor column begins with the exact short
base circuit's column. -/
theorem boolBlock_base_descriptor_at
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (Q : FairDivision.FE.BoolCircuit
      inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (f : DescriptorField)
    (i : Fin baseGates) :
    (f.table (boolBlockRawCircuit
      base Q input zero one))[i.val]'(by
        rw [f.table_length]
        have hi := i.isLt
        omega) =
      (f.table base)[i.val]'(by
        simpa only [f.table_length] using i.isLt) := by
  have hiBase : i.val < (f.table base).length := by
    simpa only [f.table_length] using i.isLt
  have hiFull : i.val < (f.table (boolBlockRawCircuit
      base Q input zero one)).length := by
    rw [f.table_length]
    have hi := i.isLt
    omega
  let j := boolBlockGateCode baseGates boolGates
    (.inl i)
  have hj : j.val = i.val :=
    baseGateCode_val baseGates boolGates i
  calc
    (f.table (boolBlockRawCircuit
        base Q input zero one))[i.val]'hiFull =
        (f.table (boolBlockRawCircuit
          base Q input zero one))[j.val]'(by
            simpa only [f.table_length] using j.isLt) := by
          simp only [hj]
    _ = f.value
        ((boolBlockRawCircuit
          base Q input zero one).gate j) :=
        f.table_at _ _
    _ = f.value
        ((base.gate i).mapWires
          (fun u => boolBlockWireCode
            baseWires boolGates (.inl u))) := by
        rw [boolBlockRawCircuit_base_gate]
    _ = f.value (base.gate i) := by
        apply descriptorField_mapWires_val
        intro u
        exact baseWireCode_val
          baseWires boolGates u
    _ = (f.table base)[i.val]'hiBase :=
        (f.table_at base i).symm

end StrongSpernerBaseDescriptorPrefix
end FairDivision.FE.Hardness
