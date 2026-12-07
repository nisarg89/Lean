import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitNorAccumulatorIncidence
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitRawInputLeaves
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedLocalWF

/-!
# Unique consumer of a tagged NOR accumulator output

A NOR output is the input of exactly one later NOR gate, or the final NOT
if it is the last accumulator. The duplicate-free sink path excludes both
at once. Disjoint wire-tag classes exclude raw gates, PURIFY gates, NOR
sink inputs, and the first NOT. The resulting gate uniqueness gives a
unique ordered input port via local gate well-formedness.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- NOR-output tags are distinct from dedicated raw-input leaves. -/
theorem sinkNorTag_ne_leafTag (u : Fin n) (slot : C.InputSlot) :
    C.sinkNorTag u ≠ C.leafTag slot := by
  simp [sinkNorTag, leafTag]

/-- A NOR output is never an input on any old-wire PURIFY path. -/
theorem sinkNorTag_ne_fanoutInputTag
    (u : Fin n) (slot : C.InputSlot) :
    C.sinkNorTag u ≠ C.fanoutInputTag slot := by
  rcases List.mem_cons.mp (C.fanoutInputTag_mem_class slot) with h | h
  · rw [h]
    simp [sinkNorTag, oldTag]
  · obtain ⟨other, _, ho⟩ := List.mem_map.mp h
    rw [← ho]
    simp [sinkNorTag, continuationTag]

/-- NOR output cannot be the input of a rewired raw gate. -/
theorem sinkNorTag_not_raw_gate_input
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (g : Fin gates) :
    wireCode (C.sinkNorTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).inputs := by
  intro hmem
  obtain ⟨slot, heq⟩ := C.taggedCircuit_raw_input_is_leaf
    hC wireCode gateCode g (wireCode (C.sinkNorTag u)) hmem
  exact C.sinkNorTag_ne_leafTag u slot (wireCode.injective heq)

/-- NOR output cannot be an input of a PURIFY gate. -/
theorem sinkNorTag_not_fanout_gate_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (slot : C.InputSlot) :
    wireCode (C.sinkNorTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inl slot)))).inputs := by
  rw [C.taggedCircuit_fanout_gate wireCode gateCode slot]
  intro hmem
  have heq : wireCode (C.sinkNorTag u) =
      wireCode (C.fanoutInputTag slot) := by
    simpa [PureGate.inputs] using hmem
  exact C.sinkNorTag_ne_fanoutInputTag u slot (wireCode.injective heq)

/-- Among NOR gates, a NOR output is read precisely when it is that
gate's accumulator input. The other input is a different tag class. -/
theorem taggedCircuit_sinkNorTag_mem_nor_inputs_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u v : Fin n) :
    wireCode (C.sinkNorTag u) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl v))))).inputs ↔
      C.sinkNorInputTag v = C.sinkNorTag u := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  constructor
  · intro hmem
    have h : wireCode (C.sinkNorTag u) =
          wireCode (C.sinkNorInputTag v) ∨
        wireCode (C.sinkNorTag u) =
          wireCode (C.fanoutSinkTag v) := by
      simpa [PureGate.inputs] using hmem
    rcases h with hleft | hright
    · exact (wireCode.injective hleft).symm
    · exact False.elim
        (C.fanoutSinkTag_ne_sinkNorTag v u
          (wireCode.injective hright).symm)
  · intro hv
    simp [PureGate.inputs, hv]

/-- The first closing NOT cannot read a NOR output. -/
theorem sinkNorTag_not_first_not_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    wireCode (C.sinkNorTag u) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr false))))).inputs := by
  rw [C.taggedCircuit_first_not wireCode gateCode]
  intro hmem
  have heq : C.sinkNorTag u = C.cycleTag false :=
    wireCode.injective (by simpa [PureGate.inputs] using hmem)
  simpa [sinkNorTag, cycleTag] using heq

/-- The final NOT reads a NOR output exactly when that output is the
terminal accumulator of the sink path. -/
theorem taggedCircuit_sinkNorTag_mem_last_not_inputs_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    wireCode (C.sinkNorTag u) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr true))))).inputs ↔
      C.closureRootTag = C.sinkNorTag u := by
  rw [C.taggedCircuit_last_not wireCode gateCode]
  constructor
  · intro hmem
    have heq : wireCode (C.sinkNorTag u) =
        wireCode C.closureRootTag := by
      simpa [PureGate.inputs] using hmem
    exact (wireCode.injective heq).symm
  · intro hroot
    simp [PureGate.inputs, hroot]

/-- A tagged NOR output has one consuming gate in the complete expanded
circuit. The path decides whether it is a later NOR input or the final
NOT input, and the tag-class exclusions eliminate every other family. -/
theorem taggedCircuit_sinkNorTag_unique_consumer_gate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.sinkNorTag u) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).inputs := by
  rcases C.sinkNorTag_path_consumer u with ⟨v, hv⟩ | hlast
  · refine ⟨gateCode (.inr (.inr (.inl v))), ?_, ?_⟩
    · exact (C.taggedCircuit_sinkNorTag_mem_nor_inputs_iff
        wireCode gateCode u v).2 hv
    · intro h hh
      generalize htag : gateCode.symm h = tag
      have hindex : gateCode tag = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      rw [← hindex] at hh
      rcases tag with g | tag
      · exact False.elim
          (C.sinkNorTag_not_raw_gate_input hC wireCode gateCode u g hh)
      rcases tag with slot | tag
      · exact False.elim
          (C.sinkNorTag_not_fanout_gate_input
            wireCode gateCode u slot hh)
      rcases tag with w | b
      · have hw := (C.taggedCircuit_sinkNorTag_mem_nor_inputs_iff
          wireCode gateCode u w).1 hh
        have hwv : w = v := C.sinkNorTag_nor_consumer_unique u w v hw hv
        subst w
        exact hindex.symm
      · cases b
        · exact False.elim
            (C.sinkNorTag_not_first_not_input wireCode gateCode u hh)
        · have hroot :=
            (C.taggedCircuit_sinkNorTag_mem_last_not_inputs_iff
              wireCode gateCode u).1 hh
          exact False.elim (C.sinkNorTag_nor_consumer_ne_final u v hv hroot)
  · refine ⟨gateCode (.inr (.inr (.inr true))), ?_, ?_⟩
    · exact (C.taggedCircuit_sinkNorTag_mem_last_not_inputs_iff
        wireCode gateCode u).2 hlast
    · intro h hh
      generalize htag : gateCode.symm h = tag
      have hindex : gateCode tag = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      rw [← hindex] at hh
      rcases tag with g | tag
      · exact False.elim
          (C.sinkNorTag_not_raw_gate_input hC wireCode gateCode u g hh)
      rcases tag with slot | tag
      · exact False.elim
          (C.sinkNorTag_not_fanout_gate_input
            wireCode gateCode u slot hh)
      rcases tag with w | b
      · have hw := (C.taggedCircuit_sinkNorTag_mem_nor_inputs_iff
          wireCode gateCode u w).1 hh
        exact False.elim (C.sinkNorTag_nor_consumer_ne_final u w hw hlast)
      · cases b
        · exact False.elim
            (C.sinkNorTag_not_first_not_input wireCode gateCode u hh)
        · exact hindex.symm

/-- Each NOR output has one ordered input port in the expanded circuit. -/
theorem taggedCircuit_sinkNorTag_unique_input_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    ∃! slot : (C.taggedCircuit wireCode gateCode).InputSlot,
      (C.taggedCircuit wireCode gateCode).slotWire slot =
        wireCode (C.sinkNorTag u) := by
  exact (C.taggedCircuit wireCode gateCode).unique_input_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode (C.sinkNorTag u))
    (C.taggedCircuit_sinkNorTag_unique_consumer_gate
      hC wireCode gateCode u)

end PureCircuit
end FairDivision.FE.Hardness
