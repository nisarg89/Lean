import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitCycleIncidence

/-!
# Global unique consumer port of the tagged fanout circuit

The closed wire allocation has six constructor cases: old roots,
occurrence leaves, PURIFY continuations, NOR outputs, and the two closing
cycle wires. Each was proved separately to have one consumer. The finite
wire-tag equivalence transfers this exhaustive case split to every `Fin`
wire of the concrete tagged circuit.

The unique producer-port theorem and the final `WellFormed` constructor
are separate remaining obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Every concrete tagged wire has one ordered consuming input port. -/
theorem taggedCircuit_unique_input_ports
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    ∀ v : Fin C.fanoutClosedWireCount,
      ∃! slot : (C.taggedCircuit wireCode gateCode).InputSlot,
        (C.taggedCircuit wireCode gateCode).slotWire slot = v := by
  intro v
  generalize htag : wireCode.symm v = tag
  have hindex : wireCode tag = v := by
    simpa [htag] using wireCode.apply_symm_apply v
  rw [← hindex]
  rcases tag with u | tag
  · exact C.taggedCircuit_fanoutClass_unique_input_port
      hC wireCode gateCode u (C.oldTag u) (by simp)
  rcases tag with pair | tag
  · obtain ⟨slot, b⟩ := pair
    cases b
    · exact C.taggedCircuit_leaf_unique_input_port
        hC wireCode gateCode slot
    · have hw : C.continuationTag slot ∈
          C.oldTag (C.slotWire slot) ::
            (C.occurrenceList (C.slotWire slot)).map
              C.continuationTag := by
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨slot,
          (C.mem_occurrenceList_iff (C.slotWire slot) slot).2 rfl, rfl⟩
      exact C.taggedCircuit_fanoutClass_unique_input_port
        hC wireCode gateCode (C.slotWire slot)
        (C.continuationTag slot) hw
  rcases tag with u | b
  · exact C.taggedCircuit_sinkNorTag_unique_input_port
      hC wireCode gateCode u
  · exact C.taggedCircuit_cycleTag_unique_input_port
      hC wireCode gateCode b

end PureCircuit
end FairDivision.FE.Hardness
