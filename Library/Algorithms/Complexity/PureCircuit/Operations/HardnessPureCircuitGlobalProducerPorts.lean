import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedCycleProducer

/-!
# Global producer ports and restricted incidence of the tagged circuit

The wire-tag encoding exhausts old wires, the two PURIFY outputs per raw
input occurrence, sink-NOR outputs, and the two closing-cycle wires. The
class-specific producer proofs give one ordered output port for every
encoded wire. Together with local gate well-formedness and the global
consumer-port proof, this is the concrete one-producer/one-consumer
`WellFormed` promise required by the FE threshold bridge.

This file is  The PPAD source and word-level reduction remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Every concrete tagged wire has one ordered producing output port. -/
theorem taggedCircuit_unique_output_ports
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    ∀ v : Fin C.fanoutClosedWireCount,
      ∃! slot : (C.taggedCircuit wireCode gateCode).OutputSlot,
        (C.taggedCircuit wireCode gateCode).outputSlotWire slot = v := by
  intro v
  generalize htag : wireCode.symm v = tag
  have hindex : wireCode tag = v := by
    simpa [htag] using wireCode.apply_symm_apply v
  rw [← hindex]
  rcases tag with u | tag
  · exact C.taggedCircuit_oldTag_unique_output_port
      hC wireCode gateCode u
  rcases tag with pair | tag
  · obtain ⟨slot, b⟩ := pair
    exact C.taggedCircuit_purifyOutputTag_unique_output_port
      hC wireCode gateCode slot b
  rcases tag with u | b
  · exact C.taggedCircuit_sinkNorTag_unique_output_port
      hC wireCode gateCode u
  · exact C.taggedCircuit_cycleTag_unique_output_port
      hC wireCode gateCode b

/-- The concrete fanout and sink closure has the exact restricted
one-producer/one-consumer incidence promise. No further graph condition
is assumed beyond the raw producer promise. -/
theorem taggedCircuit_wellFormed
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    (C.taggedCircuit wireCode gateCode).WellFormed := by
  exact (C.taggedCircuit wireCode gateCode).wellFormed_of_unique_ports
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (C.taggedCircuit_unique_output_ports hC wireCode gateCode)
    (C.taggedCircuit_unique_input_ports hC wireCode gateCode)

end PureCircuit
end FairDivision.FE.Hardness
