import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitGlobalConsumerPorts

/-!
# Producers of old raw wire tags

Rewiring changes only gate inputs, so each raw output retains its old
producer. The raw one-producer promise identifies that gate; fresh
PURIFY, NOR, and closing-NOT outputs occupy different tag classes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureGate

/-- Input rewiring preserves exactly the original outputs, renamed by
`old`; it does not apply the copy map to output wires. -/
theorem rewireInputs_outputs_image {n m : ℕ}
    (g : PureGate n) (old copy : Fin n → Fin m) :
    (g.rewireInputs old copy).outputs = g.outputs.image old := by
  cases g <;> simp [rewireInputs, outputs]

end PureGate

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- A concrete raw gate writes an old tagged wire exactly when the
original raw gate wrote the corresponding raw wire. -/
theorem taggedCircuit_raw_old_output_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (g : Fin gates) (u : Fin n) :
    wireCode (C.oldTag u) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).outputs ↔
      u ∈ (C.gate g).outputs := by
  rw [C.taggedCircuit_raw_gate wireCode gateCode g,
    PureGate.rewireInputs_outputs_image]
  constructor
  · intro hmem
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
    have hvu : v = u :=
      C.oldTag_injective (wireCode.injective heq)
    simpa [hvu] using hv
  · intro hu
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩

/-- Every output of a rewired raw gate is an old wire tag. -/
theorem taggedCircuit_raw_output_is_old
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (g : Fin gates) (w : C.ClosedWireTag)
    (hmem : wireCode w ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).outputs) :
    ∃ u : Fin n, w = C.oldTag u := by
  rw [C.taggedCircuit_raw_gate wireCode gateCode g,
    PureGate.rewireInputs_outputs_image] at hmem
  obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨u, (wireCode.injective heq).symm⟩

/-- No PURIFY gate writes an old wire. -/
theorem oldTag_not_fanout_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (slot : C.InputSlot) :
    wireCode (C.oldTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inl slot)))).outputs := by
  rw [C.taggedCircuit_fanout_gate wireCode gateCode slot]
  intro hmem
  have h : wireCode (C.oldTag u) = wireCode (C.leafTag slot) ∨
      wireCode (C.oldTag u) = wireCode (C.continuationTag slot) := by
    simpa [PureGate.outputs] using hmem
  rcases h with hleaf | hcont
  · have hne : C.oldTag u ≠ C.leafTag slot := by
      simp [oldTag, leafTag]
    exact hne (wireCode.injective hleaf)
  · exact C.oldTag_ne_continuationTag u slot (wireCode.injective hcont)

/-- No NOR gate writes an old wire. -/
theorem oldTag_not_nor_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u v : Fin n) :
    wireCode (C.oldTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl v))))).outputs := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  intro hmem
  have heq : C.oldTag u = C.sinkNorTag v :=
    wireCode.injective (by simpa [PureGate.outputs] using hmem)
  simpa [oldTag, sinkNorTag] using heq

/-- Neither closing NOT writes an old wire. -/
theorem oldTag_not_closing_not_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (b : Bool) :
    wireCode (C.oldTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr b))))).outputs := by
  cases b
  · rw [C.taggedCircuit_first_not wireCode gateCode]
    intro hmem
    have heq : C.oldTag u = C.cycleTag true :=
      wireCode.injective (by simpa [PureGate.outputs] using hmem)
    simpa [oldTag, cycleTag] using heq
  · rw [C.taggedCircuit_last_not wireCode gateCode]
    intro hmem
    have heq : C.oldTag u = C.cycleTag false :=
      wireCode.injective (by simpa [PureGate.outputs] using hmem)
    simpa [oldTag, cycleTag] using heq

/-- Each old wire is written by exactly the raw gate named in the raw
one-producer promise. -/
theorem taggedCircuit_oldTag_unique_producer_gate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.oldTag u) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).outputs := by
  obtain ⟨g, hg, huniq⟩ := hC.2 u
  refine ⟨gateCode (.inl g),
    (C.taggedCircuit_raw_old_output_iff wireCode gateCode g u).2 hg, ?_⟩
  intro h hh
  generalize htag : gateCode.symm h = tag
  have hindex : gateCode tag = h := by
    simpa [htag] using gateCode.apply_symm_apply h
  rw [← hindex] at hh
  rcases tag with other | tag
  · have hother :=
      (C.taggedCircuit_raw_old_output_iff wireCode gateCode other u).1 hh
    have heq : other = g := huniq other hother
    subst other
    exact hindex.symm
  rcases tag with slot | tag
  · exact False.elim
      (C.oldTag_not_fanout_gate_output wireCode gateCode u slot hh)
  rcases tag with v | b
  · exact False.elim
      (C.oldTag_not_nor_gate_output wireCode gateCode u v hh)
  · exact False.elim
      (C.oldTag_not_closing_not_output wireCode gateCode u b hh)

/-- Local output distinctness turns the unique producing gate into one
unique ordered output port for every old wire. -/
theorem taggedCircuit_oldTag_unique_output_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    ∃! slot : (C.taggedCircuit wireCode gateCode).OutputSlot,
      (C.taggedCircuit wireCode gateCode).outputSlotWire slot =
        wireCode (C.oldTag u) := by
  exact (C.taggedCircuit wireCode gateCode).unique_output_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode (C.oldTag u))
    (C.taggedCircuit_oldTag_unique_producer_gate
      hC wireCode gateCode u)

end PureCircuit
end FairDivision.FE.Hardness
