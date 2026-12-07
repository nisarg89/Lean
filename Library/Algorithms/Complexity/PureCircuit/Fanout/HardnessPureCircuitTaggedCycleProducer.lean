import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedNorProducer

/-!
# Producers of the two closing-cycle wire tags

The first closing NOT writes the `true` cycle wire; the last closing NOT
writes the `false` cycle wire. Every other gate output has an old,
PURIFY, or NOR tag. This proof concerns incidence only and does not
assign a Boolean value to the closing cycle.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- No rewired raw gate writes a closing-cycle wire. -/
theorem cycleTag_not_raw_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b : Bool) (g : Fin gates) :
    wireCode (C.cycleTag b) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).outputs := by
  intro hmem
  obtain ⟨u, heq⟩ := C.taggedCircuit_raw_output_is_old
    wireCode gateCode g (C.cycleTag b) hmem
  simp [cycleTag, oldTag] at heq

/-- No PURIFY gate writes a closing-cycle wire. -/
theorem cycleTag_not_fanout_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b : Bool) (slot : C.InputSlot) :
    wireCode (C.cycleTag b) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inl slot)))).outputs := by
  rw [C.taggedCircuit_fanout_gate wireCode gateCode slot]
  intro hmem
  have h : wireCode (C.cycleTag b) = wireCode (C.leafTag slot) ∨
      wireCode (C.cycleTag b) =
        wireCode (C.continuationTag slot) := by
    simpa [PureGate.outputs] using hmem
  rcases h with hleaf | hcont
  · have heq := wireCode.injective hleaf
    simp [cycleTag, leafTag] at heq
  · have heq := wireCode.injective hcont
    simp [cycleTag, continuationTag] at heq

/-- No sink NOR gate writes a closing-cycle wire. -/
theorem cycleTag_not_nor_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b : Bool) (u : Fin n) :
    wireCode (C.cycleTag b) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl u))))).outputs := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode u]
  intro hmem
  have heq : C.cycleTag b = C.sinkNorTag u :=
    wireCode.injective (by simpa [PureGate.outputs] using hmem)
  simp [cycleTag, sinkNorTag] at heq

/-- Closing NOT gate `c` writes cycle wire `b` exactly when `b` is the
opposite Boolean index. -/
theorem taggedCircuit_cycle_output_mem_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b c : Bool) :
    wireCode (C.cycleTag b) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr c))))).outputs ↔
      b = !c := by
  cases c
  · rw [C.taggedCircuit_first_not wireCode gateCode]
    constructor
    · intro hmem
      have heq : C.cycleTag b = C.cycleTag true :=
        wireCode.injective (by simpa [PureGate.outputs] using hmem)
      cases b
      · exact False.elim (C.cycleTag_false_ne_true heq)
      · rfl
    · intro hb
      cases b
      · cases hb
      · simp [PureGate.outputs]
  · rw [C.taggedCircuit_last_not wireCode gateCode]
    constructor
    · intro hmem
      have heq : C.cycleTag b = C.cycleTag false :=
        wireCode.injective (by simpa [PureGate.outputs] using hmem)
      cases b
      · rfl
      · exact False.elim (C.cycleTag_false_ne_true heq.symm)
    · intro hb
      cases b
      · simp [PureGate.outputs]
      · cases hb

/-- The two closing wires each have exactly one producing NOT gate. -/
theorem taggedCircuit_cycleTag_unique_producer_gate
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b : Bool) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.cycleTag b) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).outputs := by
  cases b
  · refine ⟨gateCode (.inr (.inr (.inr true))), ?_, ?_⟩
    · exact (C.taggedCircuit_cycle_output_mem_iff
        wireCode gateCode false true).2 rfl
    · intro h hh
      generalize htag : gateCode.symm h = tag
      have hindex : gateCode tag = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      rw [← hindex] at hh
      rcases tag with g | tag
      · exact False.elim (C.cycleTag_not_raw_gate_output
          wireCode gateCode false g hh)
      rcases tag with slot | tag
      · exact False.elim (C.cycleTag_not_fanout_gate_output
          wireCode gateCode false slot hh)
      rcases tag with u | c
      · exact False.elim (C.cycleTag_not_nor_gate_output
          wireCode gateCode false u hh)
      · have hc := (C.taggedCircuit_cycle_output_mem_iff
          wireCode gateCode false c).1 hh
        cases c
        · cases hc
        · exact hindex.symm
  · refine ⟨gateCode (.inr (.inr (.inr false))), ?_, ?_⟩
    · exact (C.taggedCircuit_cycle_output_mem_iff
        wireCode gateCode true false).2 rfl
    · intro h hh
      generalize htag : gateCode.symm h = tag
      have hindex : gateCode tag = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      rw [← hindex] at hh
      rcases tag with g | tag
      · exact False.elim (C.cycleTag_not_raw_gate_output
          wireCode gateCode true g hh)
      rcases tag with slot | tag
      · exact False.elim (C.cycleTag_not_fanout_gate_output
          wireCode gateCode true slot hh)
      rcases tag with u | c
      · exact False.elim (C.cycleTag_not_nor_gate_output
          wireCode gateCode true u hh)
      · have hc := (C.taggedCircuit_cycle_output_mem_iff
          wireCode gateCode true c).1 hh
        cases c
        · exact hindex.symm
        · cases hc

/-- Local output distinctness gives each cycle wire one ordered producer
port. -/
theorem taggedCircuit_cycleTag_unique_output_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b : Bool) :
    ∃! slot : (C.taggedCircuit wireCode gateCode).OutputSlot,
      (C.taggedCircuit wireCode gateCode).outputSlotWire slot =
        wireCode (C.cycleTag b) := by
  exact (C.taggedCircuit wireCode gateCode).unique_output_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode (C.cycleTag b))
    (C.taggedCircuit_cycleTag_unique_producer_gate wireCode gateCode b)

end PureCircuit
end FairDivision.FE.Hardness
