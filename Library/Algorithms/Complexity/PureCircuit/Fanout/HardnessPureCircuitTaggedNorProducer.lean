import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedPurifyProducer

/-!
# Producers of sink-NOR output tags

One dedicated sink NOR gate is indexed by each old wire. Its output tag
remembers that index. Raw, PURIFY, and closing NOT outputs occupy disjoint
tag classes, so the dedicated NOR is the unique producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Among sink NOR gates, the output tagged by `u` is written exactly by
NOR gate `u`. -/
theorem taggedCircuit_sinkNor_output_mem_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u v : Fin n) :
    wireCode (C.sinkNorTag u) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl v))))).outputs ↔
      u = v := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  constructor
  · intro hmem
    exact C.sinkNorTag_injective
      (wireCode.injective (by simpa [PureGate.outputs] using hmem))
  · intro huv
    subst v
    simp [PureGate.outputs]

/-- No raw gate writes a NOR output tag. -/
theorem sinkNorTag_not_raw_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (g : Fin gates) :
    wireCode (C.sinkNorTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).outputs := by
  intro hmem
  obtain ⟨v, heq⟩ := C.taggedCircuit_raw_output_is_old
    wireCode gateCode g (C.sinkNorTag u) hmem
  simp [sinkNorTag, oldTag] at heq

/-- No PURIFY gate writes a NOR output tag. -/
theorem sinkNorTag_not_fanout_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (slot : C.InputSlot) :
    wireCode (C.sinkNorTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inl slot)))).outputs := by
  rw [C.taggedCircuit_fanout_gate wireCode gateCode slot]
  intro hmem
  have h : wireCode (C.sinkNorTag u) = wireCode (C.leafTag slot) ∨
      wireCode (C.sinkNorTag u) =
        wireCode (C.continuationTag slot) := by
    simpa [PureGate.outputs] using hmem
  rcases h with hleaf | hcont
  · have heq := wireCode.injective hleaf
    simp [sinkNorTag, leafTag] at heq
  · have heq := wireCode.injective hcont
    simp [sinkNorTag, continuationTag] at heq

/-- Neither closing NOT writes a NOR output tag. -/
theorem sinkNorTag_not_closing_not_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (b : Bool) :
    wireCode (C.sinkNorTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr b))))).outputs := by
  cases b
  · rw [C.taggedCircuit_first_not wireCode gateCode]
    intro hmem
    have heq := wireCode.injective
      (by simpa [PureGate.outputs] using hmem :
        wireCode (C.sinkNorTag u) = wireCode (C.cycleTag true))
    simp [sinkNorTag, cycleTag] at heq
  · rw [C.taggedCircuit_last_not wireCode gateCode]
    intro hmem
    have heq := wireCode.injective
      (by simpa [PureGate.outputs] using hmem :
        wireCode (C.sinkNorTag u) = wireCode (C.cycleTag false))
    simp [sinkNorTag, cycleTag] at heq

/-- Each sink NOR output is written by its dedicated NOR gate alone. -/
theorem taggedCircuit_sinkNorTag_unique_producer_gate
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.sinkNorTag u) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).outputs := by
  refine ⟨gateCode (.inr (.inr (.inl u))),
    (C.taggedCircuit_sinkNor_output_mem_iff
      wireCode gateCode u u).2 rfl, ?_⟩
  intro h hh
  generalize htag : gateCode.symm h = tag
  have hindex : gateCode tag = h := by
    simpa [htag] using gateCode.apply_symm_apply h
  rw [← hindex] at hh
  rcases tag with g | tag
  · exact False.elim (C.sinkNorTag_not_raw_gate_output
      wireCode gateCode u g hh)
  rcases tag with slot | tag
  · exact False.elim (C.sinkNorTag_not_fanout_gate_output
      wireCode gateCode u slot hh)
  rcases tag with v | b
  · have hv : u = v := (C.taggedCircuit_sinkNor_output_mem_iff
      wireCode gateCode u v).1 hh
    subst v
    exact hindex.symm
  · exact False.elim (C.sinkNorTag_not_closing_not_output
      wireCode gateCode u b hh)

/-- Every sink NOR output has one ordered producing output port. -/
theorem taggedCircuit_sinkNorTag_unique_output_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    ∃! slot : (C.taggedCircuit wireCode gateCode).OutputSlot,
      (C.taggedCircuit wireCode gateCode).outputSlotWire slot =
        wireCode (C.sinkNorTag u) := by
  exact (C.taggedCircuit wireCode gateCode).unique_output_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode (C.sinkNorTag u))
    (C.taggedCircuit_sinkNorTag_unique_producer_gate
      wireCode gateCode u)

end PureCircuit
end FairDivision.FE.Hardness
