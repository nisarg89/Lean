import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitInputSlotEnumeration
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutNumericTags
import Mathlib.Data.List.Flatten
import Mathlib.Tactic

/-!
# Gate-major old-wire words and physical port offsets

Each raw gate contributes one input address, or two for NOR.  The
physical occurrence producer concatenates those one/two-cell records
and stores the preceding record length as that gate's first slot
address.  These lists agree with the shared executable semantic input
port enumeration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutInputWireRecords

/-- The exact one/two old-wire addresses read by a raw gate. -/
def inputWireRecord {n : ℕ} : PureGate n → List ℕ
  | .neg u _ => [u.val]
  | .nor u v _ => [u.val, v.val]
  | .purify u _ _ => [u.val]

theorem inputWireRecord_eq_ofFn {n : ℕ} (gate : PureGate n) :
    inputWireRecord gate =
      List.ofFn (fun port : Fin gate.inputArity => (gate.inputAt port).val) := by
  cases gate <;>
    simp [inputWireRecord, PureGate.inputArity, PureGate.inputAt,
      List.ofFn_succ]

theorem inputWireRecord_length {n : ℕ} (gate : PureGate n) :
    (inputWireRecord gate).length = gate.inputArity := by
  cases gate <;> rfl

def inputWireRecords {n gates : ℕ} (C : PureCircuit n gates) : List (List ℕ) :=
  List.ofFn (fun gate : Fin gates => inputWireRecord (C.gate gate))

def inputWireWords {n gates : ℕ} (C : PureCircuit n gates) : List ℕ :=
  (inputWireRecords C).flatten

def inputWirePrefix {n gates : ℕ} (C : PureCircuit n gates) (k : ℕ) : List ℕ :=
  ((inputWireRecords C).take k).flatten

def inputWireSuffix {n gates : ℕ} (C : PureCircuit n gates) (k : ℕ) : List ℕ :=
  ((inputWireRecords C).drop k).flatten

/-- The physical word bank is the old-wire projection of the exact
same port list used by the constructive tagged circuit. -/
theorem inputWireWords_eq_slotProjection
    {n gates : ℕ} (C : PureCircuit n gates) :
    inputWireWords C = C.allInputSlots.map (fun slot => (C.slotWire slot).val) := by
  simp [inputWireWords, inputWireRecords, PureCircuit.allInputSlots,
    PureCircuit.slotWire, inputWireRecord_eq_ofFn,
    List.ofFn_eq_map, List.flatMap, List.map_flatten, List.map_map,
    Function.comp_def]

theorem inputWireWords_length {n gates : ℕ} (C : PureCircuit n gates) :
    (inputWireWords C).length = C.fanoutSlotCount := by
  rw [inputWireWords_eq_slotProjection]
  simp [C.allInputSlots_length]

theorem inputWireWords_split {n gates : ℕ}
    (C : PureCircuit n gates) (k : ℕ) :
    inputWireWords C = inputWirePrefix C k ++ inputWireSuffix C k := by
  unfold inputWireWords inputWirePrefix inputWireSuffix
  conv_lhs => rw [← List.take_append_drop k (inputWireRecords C)]
  simp only [List.flatten_append]

theorem inputWireSuffix_step {n gates : ℕ}
    (C : PureCircuit n gates) (k : ℕ) (hk : k < gates) :
    inputWireSuffix C k = inputWireRecord (C.gate ⟨k, hk⟩) ++
      inputWireSuffix C (k + 1) := by
  unfold inputWireSuffix
  rw [← List.cons_getElem_drop_succ
    (l := inputWireRecords C) (n := k)
    (h := by simpa [inputWireRecords] using hk)]
  simp [inputWireRecords]

theorem inputWirePrefix_zero {n gates : ℕ} (C : PureCircuit n gates) :
    inputWirePrefix C 0 = [] := by simp [inputWirePrefix]

theorem inputWirePrefix_finish {n gates : ℕ} (C : PureCircuit n gates) :
    inputWirePrefix C gates = inputWireWords C := by
  unfold inputWirePrefix inputWireWords
  rw [List.take_of_length_le (by simp [inputWireRecords])]

theorem inputWireSuffix_finish {n gates : ℕ} (C : PureCircuit n gates) :
    inputWireSuffix C gates = [] := by
  unfold inputWireSuffix
  have hdrop : (inputWireRecords C).drop gates = [] :=
    List.drop_eq_nil_of_le (by simp [inputWireRecords])
  exact congrArg List.flatten hdrop

/-- The next gate appends exactly its one/two physical input words. -/
theorem inputWirePrefix_step {n gates : ℕ}
    (C : PureCircuit n gates) (k : ℕ) (hk : k < gates) :
    inputWirePrefix C (k + 1) =
      inputWirePrefix C k ++ inputWireRecord (C.gate ⟨k, hk⟩) := by
  have hleft := inputWireWords_split C k
  rw [inputWireSuffix_step C k hk] at hleft
  have hright := inputWireWords_split C (k + 1)
  rw [← List.append_assoc] at hleft
  exact (List.append_cancel_right (hleft.symm.trans hright)).symm

/-- Every finite input-slot address projects to a valid old-wire
address, including the second input of every NOR gate. -/
theorem inputWireWords_bound {n gates : ℕ} (C : PureCircuit n gates) :
    ∀ wire ∈ inputWireWords C, wire < n := by
  intro wire hwire
  rw [inputWireWords_eq_slotProjection] at hwire
  obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hwire
  exact (C.slotWire slot).isLt

end PureCircuitFanoutInputWireRecords
end FairDivision.FE.Hardness
