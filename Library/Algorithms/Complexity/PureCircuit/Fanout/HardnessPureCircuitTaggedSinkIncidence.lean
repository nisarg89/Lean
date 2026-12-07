import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedClosure
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitPathTagClasses
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitRawInputLeaves
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedLocalWF

/-!
# First consumer-incidence cases for the tagged circuit

A fanout terminal is consumed by its dedicated NOR gate. It is distinct
from every PURIFY path input, and terminals of different original wires
are distinct. Thus among the added NOR gates, its only consumer is the
second input of the NOR gate indexed by that original wire. Excluding raw
and closing-NOT inputs at the global port level is a separate step.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Different original wires leave different terminal fanout wires. -/
theorem fanoutSinkTag_injective : Function.Injective C.fanoutSinkTag := by
  intro u v huv
  by_contra hne
  exact C.fanout_tag_classes_disjoint u v hne
    (C.fanoutSinkTag u)
    (C.fanoutSinkTag_mem_class u)
    (by simpa [huv] using C.fanoutSinkTag_mem_class v)

/-- A terminal old/continuation wire never coincides with a fresh
occurrence leaf. -/
theorem fanoutSinkTag_ne_leafTag
    (u : Fin n) (slot : C.InputSlot) :
    C.fanoutSinkTag u ≠ C.leafTag slot := by
  rcases List.mem_cons.mp (C.fanoutSinkTag_mem_class u) with h | h
  · rw [h]
    simp [oldTag, leafTag]
  · obtain ⟨other, _, ho⟩ := List.mem_map.mp h
    rw [← ho]
    simp [continuationTag, leafTag]

/-- The actual rewired raw gates consume only occurrence leaves, so none
can consume a fanout terminal. -/
theorem fanoutSinkTag_not_raw_gate_input
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (g : Fin gates) :
    wireCode (C.fanoutSinkTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).inputs := by
  intro hmem
  obtain ⟨slot, heq⟩ := C.taggedCircuit_raw_input_is_leaf
    hC wireCode gateCode g (wireCode (C.fanoutSinkTag u)) hmem
  exact C.fanoutSinkTag_ne_leafTag u slot (wireCode.injective heq)

/-- A wire's terminal sink cannot also be an input to any PURIFY gate,
including one on another old wire's path. -/
theorem fanoutSinkTag_ne_fanoutInputTag
    (u : Fin n) (slot : C.InputSlot) :
    C.fanoutSinkTag u ≠ C.fanoutInputTag slot := by
  intro heq
  by_cases hsource : u = C.slotWire slot
  · subst u
    have hslot : slot ∈ C.occurrenceList (C.slotWire slot) :=
      (C.mem_occurrenceList_iff (C.slotWire slot) slot).2 rfl
    have hedge : (slot, C.fanoutInputTag slot) ∈
        FanoutPath.edges (C.oldTag (C.slotWire slot))
          C.continuationTag (C.occurrenceList (C.slotWire slot)) :=
      FanoutPath.inputWire_mem_edges
        (C.oldTag (C.slotWire slot)) C.continuationTag
        (C.occurrenceList (C.slotWire slot))
        (C.occurrenceList_nodup (C.slotWire slot)) slot hslot
    have hinput : C.fanoutInputTag slot ∈
        (FanoutPath.edges (C.oldTag (C.slotWire slot))
          C.continuationTag (C.occurrenceList (C.slotWire slot))).map
            Prod.snd :=
      List.mem_map.mpr ⟨(slot, C.fanoutInputTag slot), hedge, rfl⟩
    have hdisjoint := List.disjoint_of_nodup_append
      (C.fanout_consumer_tags_nodup (C.slotWire slot))
    exact hdisjoint hinput (by simp [heq])
  · exact C.fanout_tag_classes_disjoint u (C.slotWire slot) hsource
      (C.fanoutSinkTag u)
      (C.fanoutSinkTag_mem_class u)
      (by simpa [heq] using C.fanoutInputTag_mem_class slot)

/-- A fanout terminal is disjoint from the first closing NOT input. -/
theorem fanoutSinkTag_ne_cycleTag_false (u : Fin n) :
    C.fanoutSinkTag u ≠ C.cycleTag false := by
  rcases List.mem_cons.mp (C.fanoutSinkTag_mem_class u) with h | h
  · rw [h]
    simp [oldTag, cycleTag]
  · obtain ⟨slot, _, hs⟩ := List.mem_map.mp h
    rw [← hs]
    simp [continuationTag, cycleTag]

/-- A fanout terminal is disjoint from the final NOR accumulator read
by the last closing NOT. -/
theorem fanoutSinkTag_ne_closureRootTag (u : Fin n) :
    C.fanoutSinkTag u ≠ C.closureRootTag := by
  rcases List.mem_cons.mp (C.fanoutSinkTag_mem_class u) with ha | ha
  · rcases List.mem_cons.mp C.closureRootTag_mem_class with hb | hb
    · rw [ha, hb]
      simp [oldTag, cycleTag]
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp hb
      rw [ha, ← hv]
      simp [oldTag, sinkNorTag]
  · obtain ⟨slot, _, hs⟩ := List.mem_map.mp ha
    rcases List.mem_cons.mp C.closureRootTag_mem_class with hb | hb
    · rw [← hs, hb]
      simp [continuationTag, cycleTag]
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp hb
      rw [← hs, ← hv]
      simp [continuationTag, sinkNorTag]

/-- Neither closing NOT gate can consume an old wire's fanout terminal. -/
theorem fanoutSinkTag_not_closing_not_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (b : Bool) :
    wireCode (C.fanoutSinkTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr b))))).inputs := by
  cases b
  · rw [C.taggedCircuit_first_not wireCode gateCode]
    intro hmem
    have heq : wireCode (C.fanoutSinkTag u) =
        wireCode (C.cycleTag false) := by
      simpa [PureGate.inputs] using hmem
    exact C.fanoutSinkTag_ne_cycleTag_false u (wireCode.injective heq)
  · rw [C.taggedCircuit_last_not wireCode gateCode]
    intro hmem
    have heq : wireCode (C.fanoutSinkTag u) =
        wireCode C.closureRootTag := by
      simpa [PureGate.inputs] using hmem
    exact C.fanoutSinkTag_ne_closureRootTag u (wireCode.injective heq)

/-- Within the concrete NOR gate family, a fanout terminal is read only
by the NOR gate indexed by its original wire. -/
theorem taggedCircuit_sink_mem_nor_inputs_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u v : Fin n) :
    wireCode (C.fanoutSinkTag u) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl v))))).inputs ↔ v = u := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  constructor
  · intro hmem
    have h : wireCode (C.fanoutSinkTag u) =
          wireCode (C.sinkNorInputTag v) ∨
        wireCode (C.fanoutSinkTag u) =
          wireCode (C.fanoutSinkTag v) := by
      simpa [PureGate.inputs] using hmem
    rcases h with hleft | hright
    · have htag := wireCode.injective hleft
      exact False.elim
        (C.sinkNorInputTag_ne_fanoutSinkTag v u htag.symm)
    · exact (C.fanoutSinkTag_injective
        (wireCode.injective hright)).symm
  · intro hv
    subst v
    simp [PureGate.inputs]

/-- The fanout terminal has exactly one consuming *gate* in the full
expanded circuit: its dedicated NOR gate. This is the first complete
wire-class case of global consumer incidence. Port-level uniqueness then
follows from local gate well-formedness once that staged proof compiles. -/
theorem taggedCircuit_fanoutSink_unique_consumer_gate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.fanoutSinkTag u) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).inputs := by
  let target : Fin C.fanoutClosedGateCount :=
    gateCode (.inr (.inr (.inl u)))
  refine ⟨target, ?_, ?_⟩
  · exact (C.taggedCircuit_sink_mem_nor_inputs_iff
      wireCode gateCode u u).2 rfl
  · intro h hh
    generalize htag : gateCode.symm h = tag
    have hindex : gateCode tag = h := by
      simpa [htag] using gateCode.apply_symm_apply h
    rw [← hindex] at hh
    rcases tag with g | tag
    · exact False.elim
        (C.fanoutSinkTag_not_raw_gate_input hC wireCode gateCode u g hh)
    rcases tag with slot | tag
    · rw [C.taggedCircuit_fanout_gate wireCode gateCode slot] at hh
      have heq : wireCode (C.fanoutSinkTag u) =
          wireCode (C.fanoutInputTag slot) := by
        simpa [PureGate.inputs] using hh
      exact False.elim
        (C.fanoutSinkTag_ne_fanoutInputTag u slot
          (wireCode.injective heq))
    rcases tag with v | b
    · have hv : v = u :=
        (C.taggedCircuit_sink_mem_nor_inputs_iff
          wireCode gateCode u v).1 hh
      subst v
      exact hindex.symm
    · exact False.elim
        (C.fanoutSinkTag_not_closing_not_input
          wireCode gateCode u b hh)

/-- The terminal has exactly one ordered consumer port, the right-hand
input of its dedicated NOR gate. -/
theorem taggedCircuit_fanoutSink_unique_input_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    ∃! slot : (C.taggedCircuit wireCode gateCode).InputSlot,
      (C.taggedCircuit wireCode gateCode).slotWire slot =
        wireCode (C.fanoutSinkTag u) := by
  exact (C.taggedCircuit wireCode gateCode).unique_input_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode (C.fanoutSinkTag u))
    (C.taggedCircuit_fanoutSink_unique_consumer_gate
      hC wireCode gateCode u)

end PureCircuit
end FairDivision.FE.Hardness
