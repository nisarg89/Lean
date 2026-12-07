import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutInputWireRecords
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutRawGateFields
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutInputPortPrefix
import Mathlib.Tactic

/-!
# Physical prefix counts are the constructive dense input-slot codes

The occurrence enumerator records the number of ports preceding each
raw gate.  The shared gate-major list gives port `(g,p)` dense address
`precedingPorts(g) + p`.  This is the precise bridge from the physical
first/second slot maps to the tagged circuit's executable `slotCode`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutSlotPrefixAddresses

open PureCircuitFanoutInputWireRecords
open PureCircuitFanoutInputPortPrefix
open PureCircuitFanoutInputPortStepRAM

def inputSlotRecord {n gates : ℕ} (C : PureCircuit n gates) (g : Fin gates) :
    List C.InputSlot :=
  (List.finRange (C.gate g).inputArity).map
    (fun port => (⟨g, port⟩ : C.InputSlot))

def inputSlotRecords {n gates : ℕ} (C : PureCircuit n gates) : List (List C.InputSlot) :=
  List.ofFn (inputSlotRecord C)

def inputSlotPrefix {n gates : ℕ} (C : PureCircuit n gates) (k : ℕ) : List C.InputSlot :=
  ((inputSlotRecords C).take k).flatten

def inputSlotSuffix {n gates : ℕ} (C : PureCircuit n gates) (k : ℕ) : List C.InputSlot :=
  ((inputSlotRecords C).drop k).flatten

theorem allInputSlots_eq_records {n gates : ℕ} (C : PureCircuit n gates) :
    C.allInputSlots = (inputSlotRecords C).flatten := by
  change (List.finRange gates).flatMap (inputSlotRecord C) =
    (List.ofFn (inputSlotRecord C)).flatten
  simp only [List.ofFn_eq_map, List.flatMap]

theorem inputSlotRecord_projection {n gates : ℕ}
    (C : PureCircuit n gates) (g : Fin gates) :
    (inputSlotRecord C g).map (fun slot => (C.slotWire slot).val) =
      inputWireRecord (C.gate g) := by
  rw [inputWireRecord_eq_ofFn]
  simp [inputSlotRecord, PureCircuit.slotWire, List.ofFn_eq_map, List.map_map]

theorem inputSlotPrefix_projection {n gates : ℕ}
    (C : PureCircuit n gates) (k : ℕ) :
    (inputSlotPrefix C k).map (fun slot => (C.slotWire slot).val) =
      inputWirePrefix C k := by
  have hRecords :
      (inputSlotRecords C).map (List.map (fun slot => (C.slotWire slot).val)) =
        inputWireRecords C := by
    unfold inputSlotRecords inputWireRecords
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext g
    exact inputSlotRecord_projection C g
  simp only [inputSlotPrefix, inputWirePrefix, List.map_flatten,
    List.map_take, hRecords]

theorem inputSlotPrefix_length {n gates : ℕ}
    (C : PureCircuit n gates) (k : ℕ) :
    (inputSlotPrefix C k).length = (inputWirePrefix C k).length := by
  have h := congrArg List.length (inputSlotPrefix_projection C k)
  simpa using h

theorem allInputSlots_split {n gates : ℕ}
    (C : PureCircuit n gates) (g : Fin gates) :
    C.allInputSlots = inputSlotPrefix C g.val ++
      inputSlotRecord C g ++ inputSlotSuffix C (g.val + 1) := by
  rw [allInputSlots_eq_records]
  have h : (inputSlotRecords C).drop g.val =
      (inputSlotRecord C g) :: (inputSlotRecords C).drop (g.val + 1) := by
    have hg : g.val < (inputSlotRecords C).length := by
      simpa only [inputSlotRecords, List.length_ofFn] using g.isLt
    simpa only [inputSlotRecords, List.getElem_ofFn] using
      (List.cons_getElem_drop_succ
        (l := inputSlotRecords C) (n := g.val) (h := hg)).symm
  conv_lhs => rw [← List.take_append_drop g.val (inputSlotRecords C)]
  simp [List.flatten_append, h, inputSlotPrefix, inputSlotSuffix,
    List.append_assoc]

/-- Every ordered port's constructive code is its physical prefix
count plus the local zero/one port index. -/
theorem slotCode_eq_prefix_add_port
    {n gates : ℕ} (C : PureCircuit n gates) (g : Fin gates)
    (port : Fin (C.gate g).inputArity) :
    (C.slotCode ⟨g, port⟩).val =
      (inputWirePrefix C g.val).length + port.val := by
  let slot : C.InputSlot := ⟨g, port⟩
  have hLocal : slot ∈ inputSlotRecord C g := by
    exact List.mem_map.mpr ⟨port, by simp, rfl⟩
  have hLocalNodup : (inputSlotRecord C g).Nodup := by
    apply (List.nodup_finRange (C.gate g).inputArity).map
    intro p q h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hLocalIndex : (inputSlotRecord C g).idxOf slot = port.val := by
    let p : Fin (inputSlotRecord C g).length :=
      ⟨port.val, by simp [inputSlotRecord]⟩
    simpa [inputSlotRecord, p, slot] using hLocalNodup.idxOf_getElem p
  have hNodup := C.allInputSlots_nodup
  rw [allInputSlots_split C g, List.append_assoc] at hNodup
  have hNotBefore : slot ∉ inputSlotPrefix C g.val := by
    intro hBefore
    have hDisjoint := (List.nodup_append.mp hNodup).2.2
    exact hDisjoint slot hBefore slot (List.mem_append_left _ hLocal) rfl
  change (C.slotCode slot).val =
    (inputWirePrefix C g.val).length + port.val
  rw [C.slotCode_val, allInputSlots_split C g, List.append_assoc,
    List.idxOf_append_of_notMem hNotBefore,
    List.idxOf_append_of_mem hLocal, hLocalIndex,
    inputSlotPrefix_length]

/-- The physically stored first slot map is exactly the semantic
first-input-port dense code. -/
theorem firstSlotWords_eq_code {n gates : ℕ}
    (C : PureCircuit n gates) (g : Fin gates) :
    (firstSlotWords C)[g.val]'(by
      simpa only [firstSlotWords, List.length_ofFn] using g.isLt) =
        (C.slotCode (C.firstPortSlot g)).val := by
  rw [firstSlotWords_at, slotCode_eq_prefix_add_port]
  simp [PureCircuit.firstPortSlot]

/-- On NOR rows, the physically stored second slot is exactly the
semantic second-input-port dense code. -/
theorem secondSlotWords_eq_code_of_nor {n gates : ℕ}
    (C : PureCircuit n gates) (g : Fin gates)
    (hNor : StrongSpernerGateDescriptorRAM.tag1 (C.gate g) = 1) :
    (secondSlotWords C)[g.val]'(by
      simpa only [secondSlotWords, List.length_ofFn] using g.isLt) =
        (C.slotCode (C.lastPortSlot g)).val := by
  rw [secondSlotWords_at, slotCode_eq_prefix_add_port]
  cases hgate : C.gate g <;>
    simp_all [secondSlotValue, PureCircuit.lastPortSlot,
      PureGate.inputArity, StrongSpernerGateDescriptorRAM.tag1]

end PureCircuitFanoutSlotPrefixAddresses
end FairDivision.FE.Hardness
