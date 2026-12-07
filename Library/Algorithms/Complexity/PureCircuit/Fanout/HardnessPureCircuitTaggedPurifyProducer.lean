import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedRawProducer

/-!
# Producers of PURIFY copy leaves and continuation wires

Each ordered raw-input occurrence contributes exactly one PURIFY gate.
Its two output positions produce the occurrence's distinct leaf and
continuation tags. The tag records the occurrence and position, so all
other gate families are disjoint producers.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The two outputs of a PURIFY gate, indexed by the Boolean output
position, before their explicit `Fin` encoding. -/
def purifyOutputTag (slot : C.InputSlot) (b : Bool) :
    C.ClosedWireTag :=
  .inr (.inl (slot, b))

/-- The indexed output tags agree with the leaf and continuation names
used by the fanout path and raw-gate rewiring. -/
theorem purifyOutputTag_false (slot : C.InputSlot) :
    C.purifyOutputTag slot false = C.leafTag slot := rfl

theorem purifyOutputTag_true (slot : C.InputSlot) :
    C.purifyOutputTag slot true = C.continuationTag slot := rfl

/-- A PURIFY output belongs to a tagged PURIFY gate precisely when the
occurrence index is that gate's index. The Boolean position may be either
of its two distinct outputs. -/
theorem taggedCircuit_purify_output_mem_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot other : C.InputSlot) (b : Bool) :
    wireCode (C.purifyOutputTag slot b) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inl other)))).outputs ↔
      slot = other := by
  rw [C.taggedCircuit_fanout_gate wireCode gateCode other]
  constructor
  · intro hmem
    have h : wireCode (C.purifyOutputTag slot b) =
          wireCode (C.leafTag other) ∨
        wireCode (C.purifyOutputTag slot b) =
          wireCode (C.continuationTag other) := by
      simpa [PureGate.outputs] using hmem
    rcases h with hleaf | hcont
    · have hp : (slot, b) = (other, false) := by
        simpa [purifyOutputTag, leafTag] using wireCode.injective hleaf
      exact congrArg Prod.fst hp
    · have hp : (slot, b) = (other, true) := by
        simpa [purifyOutputTag, continuationTag] using
          wireCode.injective hcont
      exact congrArg Prod.fst hp
  · intro hslot
    subst other
    cases b <;>
      simp [PureGate.outputs, purifyOutputTag, leafTag, continuationTag]

/-- No raw gate writes a PURIFY leaf or continuation. -/
theorem purifyOutputTag_not_raw_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) (b : Bool) (g : Fin gates) :
    wireCode (C.purifyOutputTag slot b) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).outputs := by
  intro hmem
  obtain ⟨u, hu⟩ := C.taggedCircuit_raw_output_is_old
    wireCode gateCode g (C.purifyOutputTag slot b) hmem
  cases b <;> simp [purifyOutputTag, oldTag] at hu

/-- No sink NOR gate writes a PURIFY leaf or continuation. -/
theorem purifyOutputTag_not_nor_gate_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) (b : Bool) (v : Fin n) :
    wireCode (C.purifyOutputTag slot b) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl v))))).outputs := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  intro hmem
  have heq : C.purifyOutputTag slot b = C.sinkNorTag v :=
    wireCode.injective (by simpa [PureGate.outputs] using hmem)
  simp [purifyOutputTag, sinkNorTag] at heq

/-- Neither closing NOT gate writes a PURIFY leaf or continuation. -/
theorem purifyOutputTag_not_closing_not_output
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) (b c : Bool) :
    wireCode (C.purifyOutputTag slot b) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr c))))).outputs := by
  cases c
  · rw [C.taggedCircuit_first_not wireCode gateCode]
    intro hmem
    have heq : C.purifyOutputTag slot b = C.cycleTag true :=
      wireCode.injective (by simpa [PureGate.outputs] using hmem)
    simp [purifyOutputTag, cycleTag] at heq
  · rw [C.taggedCircuit_last_not wireCode gateCode]
    intro hmem
    have heq : C.purifyOutputTag slot b = C.cycleTag false :=
      wireCode.injective (by simpa [PureGate.outputs] using hmem)
    simp [purifyOutputTag, cycleTag] at heq

/-- Each leaf and continuation is written by its occurrence's PURIFY
gate and no other gate. -/
theorem taggedCircuit_purifyOutputTag_unique_producer_gate
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) (b : Bool) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.purifyOutputTag slot b) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).outputs := by
  refine ⟨gateCode (.inr (.inl slot)),
    (C.taggedCircuit_purify_output_mem_iff
      wireCode gateCode slot slot b).2 rfl, ?_⟩
  intro h hh
  generalize htag : gateCode.symm h = tag
  have hindex : gateCode tag = h := by
    simpa [htag] using gateCode.apply_symm_apply h
  rw [← hindex] at hh
  rcases tag with g | tag
  · exact False.elim (C.purifyOutputTag_not_raw_gate_output
      wireCode gateCode slot b g hh)
  rcases tag with other | tag
  · have hslot : slot = other :=
      (C.taggedCircuit_purify_output_mem_iff
        wireCode gateCode slot other b).1 hh
    have hsame : other = slot := hslot.symm
    subst other
    exact hindex.symm
  rcases tag with v | c
  · exact False.elim (C.purifyOutputTag_not_nor_gate_output
      wireCode gateCode slot b v hh)
  · exact False.elim (C.purifyOutputTag_not_closing_not_output
      wireCode gateCode slot b c hh)

/-- Each PURIFY leaf and continuation has one ordered producer port. -/
theorem taggedCircuit_purifyOutputTag_unique_output_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) (b : Bool) :
    ∃! target : (C.taggedCircuit wireCode gateCode).OutputSlot,
      (C.taggedCircuit wireCode gateCode).outputSlotWire target =
        wireCode (C.purifyOutputTag slot b) := by
  exact (C.taggedCircuit wireCode gateCode).unique_output_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode (C.purifyOutputTag slot b))
    (C.taggedCircuit_purifyOutputTag_unique_producer_gate
      wireCode gateCode slot b)

end PureCircuit
end FairDivision.FE.Hardness
