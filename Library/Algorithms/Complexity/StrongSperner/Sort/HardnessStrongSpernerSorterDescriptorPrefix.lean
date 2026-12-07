import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericDescriptorCopyTableRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterAssembly
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseDescriptorPrefix
import Mathlib.Tactic

/-!
# Exact preliminary descriptor prefix of the sorter circuit

Every old label-stage gate retains its numeric gate and wire
addresses when the coordinate-wise sorter gates are appended. Thus
its six descriptor words are an exact prefix of the sorter-extended
circuit's six words.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterDescriptorPrefix

open StrongSpernerBaseDescriptorPrefix
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

/-- The old gate's address is unchanged under the parallel sorter
sum encoding. -/
theorem sorterOldGateCode_val
    (oldGates N K : ℕ)
    (i : Fin oldGates) :
    (parallelSorterGateCode oldGates N K
      (.inl i)).val = i.val := by
  simp [parallelSorterGateCode]

/-- The old wire's address is unchanged under the sorter extension. -/
theorem sorterOldWire_val
    {oldWires N K : ℕ}
    (u : Fin oldWires) :
    (parallelSorterOldWire
      (N := N) (K := K) u).val = u.val := by
  simp [parallelSorterOldWire,
    parallelSorterWireCode]

/-- Every preliminary gate has the same six numeric descriptors at
its old address in the sorter-extended circuit. -/
theorem paperSorter_descriptor_prefix_at
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (f : DescriptorField)
    (i : Fin (C.labelStageGates q)) :
    (f.table
      (freePurifyStrongSpernerSorterCircuit
        C hM q))[i.val]'(by
          rw [f.table_length]
          exact i.isLt.trans_le (Nat.le_add_right _ _)) =
      (f.table
        (freePurifyStrongSpernerCircuit
          C hM q))[i.val]'(by rw [f.table_length]; exact i.isLt) := by
  let old : PureCircuit (C.labelStageWires q) (C.labelStageGates q) :=
    freePurifyStrongSpernerCircuit C hM q
  let D := freePurifyStrongSpernerSorterCircuit
    C hM q
  let j := parallelSorterGateCode
    (C.labelStageGates q) N (q + 1)
    (.inl i)
  have hj : j.val = i.val :=
    sorterOldGateCode_val
      (C.labelStageGates q) N (q + 1) i
  have hjBound : j.val < (f.table D).length := by
    rw [f.table_length]
    exact j.isLt
  have hiBound : i.val < (f.table D).length := hj ▸ hjBound
  have hOldBound : i.val < (f.table old).length := by
    rw [f.table_length]
    exact i.isLt
  have hGate : D.gate j =
      (old.gate i).mapWires (parallelSorterOldWire (N := N) (K := q + 1)) :=
    parallelSorterRawCircuit_base_gate (C.labelStageWires_pos q)
      old (C.labelStageOutputWireAt hM) i
  calc
    (f.table D)[i.val]'hiBound =
        (f.table D)[j.val]'hjBound := by simp only [hj]
    _ = f.value (D.gate j) :=
      f.table_at D j
    _ = f.value
        ((old.gate i).mapWires
          (parallelSorterOldWire (N := N) (K := q + 1))) := congrArg f.value hGate
    _ = f.value (old.gate i) :=
      descriptorField_mapWires_val f _
        (sorterOldWire_val (N := N) (K := q + 1)) (old.gate i)
    _ = (f.table old)[i.val]'hOldBound :=
      (f.table_at old i).symm

end StrongSpernerSorterDescriptorPrefix
end FairDivision.FE.Hardness
