import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitAllocationTags
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitInputSlotEnumeration

/-!
# A concrete occurrence order for every raw wire

Each gate-input slot is listed exactly once in the list of its source wire.
The executable gate-major input-port list is filtered by its source
wire. The compiler uses this same order for its dense slot addresses
and each wire's PURIFY comb.
This is the bridge from the sigma-fiber count to the named PURIFY combs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The ordered input slots which read a particular raw wire. -/
def occurrenceList (u : Fin n) : List C.InputSlot :=
  C.allInputSlots.filter (fun slot => decide (C.slotWire slot = u))

/-- A slot occurs in its wire's list, and no other slots occur there. -/
theorem mem_occurrenceList_iff (u : Fin n) (slot : C.InputSlot) :
    slot ∈ C.occurrenceList u ↔ C.slotWire slot = u := by
  simp [occurrenceList, C.mem_allInputSlots]

/-- There are no duplicate consumers within one wire's fanout list. -/
theorem occurrenceList_nodup (u : Fin n) :
    (C.occurrenceList u).Nodup := by
  exact List.Nodup.filter _ C.allInputSlots_nodup

/-- The list length equals the cardinality of its sigma fiber. -/
theorem occurrenceList_length (u : Fin n) :
    (C.occurrenceList u).length = Fintype.card (C.Occurrence u) := by
  have hset : (C.occurrenceList u).toFinset =
      (Finset.univ : Finset C.InputSlot).filter
        (fun slot => C.slotWire slot = u) := by
    ext slot
    simp [C.mem_occurrenceList_iff]
  rw [← List.toFinset_card_of_nodup (C.occurrenceList_nodup u), hset]
  simp [Fintype.card_subtype]

/-- The total number of list entries is the raw ordered-input count. -/
theorem occurrenceList_total_length :
    (∑ u : Fin n, (C.occurrenceList u).length) = C.fanoutSlotCount := by
  simp only [C.occurrenceList_length]
  exact C.occurrence_card_sum

end PureCircuit
end FairDivision.FE.Hardness
