import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutStreamingSimulation
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutStreamingMeaning
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutCurrentInitRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPurifyRowsRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSinkRowsRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutInputWireRecords
import Mathlib.Tactic

/-!
# Physical numeric route arrays equal the tagged predecessor and sink banks

The gate-major old-wire list is represented as an ordinary RAM array.
The actual physical scan uses natural occurrence and old-wire indices.
An injective-index simulation identifies its full predecessor table
and its final current-continuation table with the exact tagged arrays
consumed by the closed descriptor writers.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutNumericRouteMeaning

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open PureCircuitFanoutInputWireRecords
open PureCircuitFanoutRouteLoopRAM
open PureCircuitFanoutPurifyRowsRAM
open PureCircuitFanoutSinkRowsRAM
open FanoutRoutePrefixState
open FanoutStreamingSimulation

/-- Total cell function of the physically enumerated old-wire bank. -/
def oldWireAt {n gates : ℕ} (C : PureCircuit n gates) (i : ℕ) : ℕ :=
  (inputWireWords C).getD i 0

theorem inputWireWords_eq_arrOf {n gates : ℕ} (C : PureCircuit n gates) :
    inputWireWords C = arrOf C.fanoutSlotCount (oldWireAt C) := by
  apply List.ext_getElem
  · simp [inputWireWords_length]
  · intro i hi hj
    simp [arrOf, oldWireAt, List.getD_eq_getElem?_getD, hi]

theorem oldWireAt_bound {n gates : ℕ} (C : PureCircuit n gates)
    (i : ℕ) (hi : i < C.fanoutSlotCount) : oldWireAt C i < n := by
  have hi' : i < (inputWireWords C).length := by simpa [inputWireWords_length] using hi
  have hMem := List.getElem_mem hi'
  have h := inputWireWords_bound C (inputWireWords C)[i] hMem
  simpa [oldWireAt, List.getD_eq_getElem?_getD, hi'] using h

/-- The executable slot code's inverse retrieves the same list cell. -/
theorem allInputSlots_get_code {n gates : ℕ} (C : PureCircuit n gates)
    (i : Fin C.fanoutSlotCount) :
    C.allInputSlots[i.val]'(by rw [C.allInputSlots_length]; exact i.isLt) =
      C.slotCode.symm i := by
  let j : Fin C.allInputSlots.length :=
    ⟨i.val, by rw [C.allInputSlots_length]; exact i.isLt⟩
  have hIndex : C.allInputSlots.idxOf (C.allInputSlots[j.val]'j.isLt) = i.val :=
    C.allInputSlots_nodup.idxOf_getElem j.val j.isLt
  apply C.slotCode.injective
  apply Fin.ext
  simpa [C.slotCode_val] using hIndex

theorem allInputSlots_eq_ofFn_code {n gates : ℕ} (C : PureCircuit n gates) :
    C.allInputSlots = List.ofFn C.slotCode.symm := by
  apply List.ext_getElem
  · simp [C.allInputSlots_length]
  · intro i hi hj
    simpa using allInputSlots_get_code C
      (⟨i, by simpa [C.allInputSlots_length] using hi⟩ : Fin C.fanoutSlotCount)

theorem oldWireAt_code {n gates : ℕ} (C : PureCircuit n gates)
    (i : Fin C.fanoutSlotCount) :
    oldWireAt C i.val = (C.slotWire (C.slotCode.symm i)).val := by
  rw [oldWireAt, inputWireWords_eq_slotProjection,
    List.getD_eq_getElem _ _ (by simpa only [List.length_map, C.allInputSlots_length] using i.isLt),
    List.getElem_map, allInputSlots_get_code]

private theorem finRange_values (t : ℕ) :
    (List.finRange t).map Fin.val = List.range t := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

/-- Both actual numeric route outputs agree with their exact tagged
semantic arrays.  Zero input occurrences and zero old wires are
included by the same finite scan proof. -/
theorem numericRouteArrays_exact {n gates : ℕ} (C : PureCircuit n gates) :
    predecessorWords C.fanoutSlotCount (oldWireAt C)
        (continuationAddress n) id = predecessorTagWords C ∧
      arrOf n (stateAt (oldWireAt C) (continuationAddress n) id C.fanoutSlotCount) =
        sinkTagWords C := by
  let t := C.fanoutSlotCount
  let encode : C.ClosedWireTag → ℕ := fun tag =>
    (C.closedWireCode C.slotCode tag).val
  let finitePhysical := FanoutStreamingRoutes.scan
    (fun i : Fin t => oldWireAt C i.val)
    (fun i : Fin t => continuationAddress n i.val) id (List.finRange t)
  let numericPhysical := FanoutStreamingRoutes.scan
    (oldWireAt C) (continuationAddress n) id (List.range t)
  have hSemKeys : (List.finRange t).map C.slotCode.symm = C.allInputSlots := by
    rw [allInputSlots_eq_ofFn_code, List.ofFn_eq_map]
  have hSource (i : Fin t) :
      oldWireAt C i.val = Fin.val (C.slotWire (C.slotCode.symm i)) :=
    oldWireAt_code C i
  have hContinuation (i : Fin t) :
      continuationAddress n i.val = encode (C.continuationTag (C.slotCode.symm i)) := by
    simp [continuationAddress, encode, C.closedWireCode_continuation_numeric]
  have hInitial (u : Fin n) : id u.val = encode (C.oldTag u) := by
    simp [encode, C.closedWireCode_old_numeric]
  have hSim := scan_simulates (Fin.val : Fin n → ℕ) Fin.val_injective
    encode C.slotCode.symm C.slotWire C.continuationTag
    (fun i : Fin t => oldWireAt C i.val)
    (fun i : Fin t => continuationAddress n i.val)
    (List.finRange t) C.oldTag id
    (fun i _ => hSource i) (fun i _ => hContinuation i) hInitial
  simp only [hSemKeys] at hSim
  change
    (finitePhysical.1.map (fun pair => (C.slotCode.symm pair.1, pair.2)) =
      C.fanoutRouteStream.1.map (fun pair => (pair.1, encode pair.2))) ∧
      (∀ u : Fin n, finitePhysical.2 u.val = encode (C.fanoutRouteStream.2 u)) at hSim
  have hNumeric := scan_map_keys (oldWireAt C) (continuationAddress n)
    (Fin.val : Fin t → ℕ) (List.finRange t) id
  rw [finRange_values] at hNumeric
  change numericPhysical =
    (finitePhysical.1.map (fun pair => (pair.1.val, pair.2)), finitePhysical.2) at hNumeric
  have hPredecessorValues : numericPhysical.1.map Prod.snd =
      C.allInputSlots.map (fun slot => encode (C.fanoutInputTag slot)) := by
    have h := congrArg (List.map Prod.snd) hSim.1
    rw [C.fanoutRouteStream_table] at h
    simp only [List.map_map, Function.comp_def] at h
    rw [hNumeric, List.map_map]
    exact h
  constructor
  · have hPhysicalValues : numericPhysical.1.map Prod.snd =
        predecessorWords t (oldWireAt C) (continuationAddress n) id := by
      change (FanoutStreamingRoutes.scan (oldWireAt C) (continuationAddress n) id
        (List.range t)).1.map Prod.snd = _
      rw [scan_range_predecessors]
      apply List.ext_getElem (by simp [predecessorWords])
      intro i hi hj
      simp [predecessorWords]
    rw [← hPhysicalValues, hPredecessorValues, allInputSlots_eq_ofFn_code]
    simp [predecessorTagWords, encode, List.map_ofFn, Function.comp_def]
  · apply List.ext_getElem (by simp [sinkTagWords])
    intro i hi hj
    have hu : i < n := by simpa using hi
    have hCell := hSim.2 (⟨i, hu⟩ : Fin n)
    have hState := congrArg Prod.snd hNumeric
    have hStateAt := scan_range_state (oldWireAt C) (continuationAddress n) id t
    have hCurrent :
        stateAt (oldWireAt C) (continuationAddress n) id t i =
          encode (C.fanoutSinkTag (⟨i, hu⟩ : Fin n)) := by
      rw [←hStateAt]
      change numericPhysical.2 i=encode (C.fanoutSinkTag (⟨i,hu⟩ : Fin n))
      rw [hState]
      simpa [C.fanoutRouteStream_sink] using hCell
    simpa [arrOf, sinkTagWords, encode] using hCurrent

end PureCircuitFanoutNumericRouteMeaning
end FairDivision.FE.Hardness
