import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOccurrenceLeafIncidence

/-!
# Unique consumers of the two closing-cycle wires

The closing NOT input (`false`) is read by the first NOT. The first NOT
output (`true`) starts the NOR accumulator path and is read by its first
NOR, or by the last NOT when the old circuit has zero wires. The ordered,
duplicate-free sink path excludes every second consumer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Sink accumulator inputs are distinct across NOR gates. -/
theorem sinkNorInputTag_injective : Function.Injective C.sinkNorInputTag := by
  intro u v heq
  have huEdge : (u, C.sinkNorInputTag u) ∈
      FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder :=
    FanoutPath.inputWire_mem_edges
      (C.cycleTag true) C.sinkNorTag C.sinkOrder
      C.sinkOrder_nodup u (by simp [sinkOrder])
  have hvEdge : (v, C.sinkNorInputTag v) ∈
      FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder :=
    FanoutPath.inputWire_mem_edges
      (C.cycleTag true) C.sinkNorTag C.sinkOrder
      C.sinkOrder_nodup v (by simp [sinkOrder])
  have hnodup : ((FanoutPath.edges (C.cycleTag true)
      C.sinkNorTag C.sinkOrder).map Prod.snd).Nodup :=
    (List.nodup_append'.mp C.sink_accumulator_tags_nodup).1
  have hpair := List.inj_on_of_nodup_map hnodup
    huEdge hvEdge (by simpa [heq])
  exact congrArg Prod.fst hpair

/-- No NOR gate reads the terminal accumulator of the same sink path. -/
theorem sinkNorInputTag_ne_closureRootTag (v : Fin n) :
    C.sinkNorInputTag v ≠ C.closureRootTag := by
  have hvEdge : (v, C.sinkNorInputTag v) ∈
      FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder :=
    FanoutPath.inputWire_mem_edges
      (C.cycleTag true) C.sinkNorTag C.sinkOrder
      C.sinkOrder_nodup v (by simp [sinkOrder])
  have hmember : C.sinkNorInputTag v ∈
      (FanoutPath.edges (C.cycleTag true)
        C.sinkNorTag C.sinkOrder).map Prod.snd :=
    List.mem_map.mpr ⟨(v, C.sinkNorInputTag v), hvEdge, rfl⟩
  have hdisjoint :=
    List.disjoint_of_nodup_append C.sink_accumulator_tags_nodup
  intro heq
  exact hdisjoint hmember (by simp [heq])

/-- The first NOT output is consumed by a NOR gate, or is directly the
final NOT input when the sink order is empty. -/
theorem cycleTag_true_path_consumer :
    (∃ v : Fin n, C.sinkNorInputTag v = C.cycleTag true) ∨
      C.closureRootTag = C.cycleTag true := by
  have hmember : C.cycleTag true ∈
      C.cycleTag true :: C.sinkOrder.map C.sinkNorTag := by simp
  have hpath : C.cycleTag true ∈
      (FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder).map
          Prod.snd ++ [C.closureRootTag] := by
    simpa [closureRootTag, FanoutPath.edges_inputs_and_terminal] using hmember
  rcases List.mem_append.mp hpath with hedge | hlast
  · obtain ⟨pair, hpair, hp⟩ := List.mem_map.mp hedge
    obtain ⟨v, input⟩ := pair
    have hinput : input = C.cycleTag true := hp
    subst input
    exact Or.inl ⟨v,
      C.sinkNorInputTag_of_path_edge v (C.cycleTag true) hpair⟩
  · have heq : C.cycleTag true = C.closureRootTag := by simpa using hlast
    exact Or.inr heq.symm

/-- The closing-cycle tags are distinct. -/
theorem cycleTag_false_ne_true :
    C.cycleTag false ≠ C.cycleTag true := by
  simp [cycleTag]

/-- Neither closing-cycle tag is an occurrence leaf. -/
theorem cycleTag_ne_leafTag (b : Bool) (slot : C.InputSlot) :
    C.cycleTag b ≠ C.leafTag slot := by
  simp [cycleTag, leafTag]

/-- A closing-cycle tag cannot be a PURIFY path input. -/
theorem cycleTag_not_fanout_gate_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b : Bool) (slot : C.InputSlot) :
    wireCode (C.cycleTag b) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inl slot)))).inputs := by
  intro hmem
  have heq := (C.taggedCircuit_fanoutClass_mem_purify_inputs_iff
    wireCode gateCode (C.cycleTag b) slot).1 hmem
  exact C.fanoutClassTag_ne_cycleTag
    (C.slotWire slot) (C.fanoutInputTag slot)
    (C.fanoutInputTag_mem_class slot) b heq.symm

/-- A raw gate reads an occurrence leaf, never a closing-cycle tag. -/
theorem cycleTag_not_raw_gate_input
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b : Bool) (g : Fin gates) :
    wireCode (C.cycleTag b) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).inputs := by
  intro hmem
  obtain ⟨slot, heq⟩ := C.taggedCircuit_raw_input_is_leaf
    hC wireCode gateCode g (wireCode (C.cycleTag b)) hmem
  exact C.cycleTag_ne_leafTag b slot (wireCode.injective heq)

/-- The first NOT input never appears in a NOR gate. -/
theorem cycleTag_false_not_nor_gate_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (v : Fin n) :
    wireCode (C.cycleTag false) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl v))))).inputs := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  intro hmem
  have h : wireCode (C.cycleTag false) =
        wireCode (C.sinkNorInputTag v) ∨
      wireCode (C.cycleTag false) =
        wireCode (C.fanoutSinkTag v) := by
    simpa [PureGate.inputs] using hmem
  rcases h with hacc | hsink
  · have heq := wireCode.injective hacc
    rcases List.mem_cons.mp (C.sinkNorInputTag_mem_class v) with hc | hn
    · exact C.cycleTag_false_ne_true (heq.trans hc)
    · obtain ⟨t, _, ht⟩ := List.mem_map.mp hn
      have hne : C.cycleTag false ≠ C.sinkNorTag t := by
        simp [cycleTag, sinkNorTag]
      exact hne (heq.trans ht.symm)
  · exact C.fanoutClassTag_ne_cycleTag v (C.fanoutSinkTag v)
      (C.fanoutSinkTag_mem_class v) false (wireCode.injective hsink).symm

/-- The first NOT reads the `false` cycle wire. -/
theorem taggedCircuit_cycleFalse_mem_first_not
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    wireCode (C.cycleTag false) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr false))))).inputs := by
  rw [C.taggedCircuit_first_not wireCode gateCode]
  simp [PureGate.inputs]

/-- The last NOT cannot read the `false` cycle wire. -/
theorem cycleTag_false_not_last_not_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    wireCode (C.cycleTag false) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr true))))).inputs := by
  rw [C.taggedCircuit_last_not wireCode gateCode]
  intro hmem
  exact C.closureRootTag_ne_cycleTag_false
    (wireCode.injective (by simpa [PureGate.inputs] using hmem)).symm

/-- The `false` closing wire has exactly one consuming gate. -/
theorem taggedCircuit_cycleFalse_unique_consumer_gate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.cycleTag false) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).inputs := by
  refine ⟨gateCode (.inr (.inr (.inr false))),
    C.taggedCircuit_cycleFalse_mem_first_not wireCode gateCode, ?_⟩
  intro h hh
  generalize htag : gateCode.symm h = tag
  have hindex : gateCode tag = h := by
    simpa [htag] using gateCode.apply_symm_apply h
  rw [← hindex] at hh
  rcases tag with g | tag
  · exact False.elim (C.cycleTag_not_raw_gate_input
      hC wireCode gateCode false g hh)
  rcases tag with slot | tag
  · exact False.elim (C.cycleTag_not_fanout_gate_input
      wireCode gateCode false slot hh)
  rcases tag with v | b
  · exact False.elim (C.cycleTag_false_not_nor_gate_input
      wireCode gateCode v hh)
  · cases b
    · exact hindex.symm
    · exact False.elim (C.cycleTag_false_not_last_not_input
        wireCode gateCode hh)

/-- The `true` cycle wire occurs in a NOR gate precisely when it is that
NOR gate's accumulator input. Its fanout terminal input is disjoint. -/
theorem taggedCircuit_cycleTrue_mem_nor_inputs_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (v : Fin n) :
    wireCode (C.cycleTag true) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl v))))).inputs ↔
      C.sinkNorInputTag v = C.cycleTag true := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  constructor
  · intro hmem
    have h : wireCode (C.cycleTag true) =
          wireCode (C.sinkNorInputTag v) ∨
        wireCode (C.cycleTag true) =
          wireCode (C.fanoutSinkTag v) := by
      simpa [PureGate.inputs] using hmem
    rcases h with hacc | hsink
    · exact (wireCode.injective hacc).symm
    · exact False.elim (C.fanoutClassTag_ne_cycleTag
        v (C.fanoutSinkTag v) (C.fanoutSinkTag_mem_class v)
        true (wireCode.injective hsink).symm)
  · intro heq
    simp [PureGate.inputs, heq]

/-- The last NOT reads `true` exactly when the sink path is empty. -/
theorem taggedCircuit_cycleTrue_mem_last_not_inputs_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    wireCode (C.cycleTag true) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr true))))).inputs ↔
      C.closureRootTag = C.cycleTag true := by
  rw [C.taggedCircuit_last_not wireCode gateCode]
  constructor
  · intro hmem
    have heq : wireCode (C.cycleTag true) =
        wireCode C.closureRootTag := by
      simpa [PureGate.inputs] using hmem
    exact (wireCode.injective heq).symm
  · intro hroot
    simp [PureGate.inputs, hroot]

/-- The first NOT reads `false`, never its `true` output. -/
theorem cycleTag_true_not_first_not_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    wireCode (C.cycleTag true) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr false))))).inputs := by
  rw [C.taggedCircuit_first_not wireCode gateCode]
  intro hmem
  exact C.cycleTag_false_ne_true
    (wireCode.injective (by simpa [PureGate.inputs] using hmem)).symm

/-- The `true` closing wire has one consuming gate, including the empty
sink-order case where the last NOT consumes it directly. -/
theorem taggedCircuit_cycleTrue_unique_consumer_gate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.cycleTag true) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).inputs := by
  rcases C.cycleTag_true_path_consumer with ⟨v, hv⟩ | hlast
  · refine ⟨gateCode (.inr (.inr (.inl v))), ?_, ?_⟩
    · exact (C.taggedCircuit_cycleTrue_mem_nor_inputs_iff
        wireCode gateCode v).2 hv
    · intro h hh
      generalize htag : gateCode.symm h = tag
      have hindex : gateCode tag = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      rw [← hindex] at hh
      rcases tag with g | tag
      · exact False.elim (C.cycleTag_not_raw_gate_input
          hC wireCode gateCode true g hh)
      rcases tag with slot | tag
      · exact False.elim (C.cycleTag_not_fanout_gate_input
          wireCode gateCode true slot hh)
      rcases tag with w | b
      · have hw := (C.taggedCircuit_cycleTrue_mem_nor_inputs_iff
          wireCode gateCode w).1 hh
        have hwv : w = v := C.sinkNorInputTag_injective
          (hw.trans hv.symm)
        subst w
        exact hindex.symm
      · cases b
        · exact False.elim (C.cycleTag_true_not_first_not_input
            wireCode gateCode hh)
        · have hroot :=
            (C.taggedCircuit_cycleTrue_mem_last_not_inputs_iff
              wireCode gateCode).1 hh
          exact False.elim (C.sinkNorInputTag_ne_closureRootTag v
            (hv.trans hroot.symm))
  · refine ⟨gateCode (.inr (.inr (.inr true))), ?_, ?_⟩
    · exact (C.taggedCircuit_cycleTrue_mem_last_not_inputs_iff
        wireCode gateCode).2 hlast
    · intro h hh
      generalize htag : gateCode.symm h = tag
      have hindex : gateCode tag = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      rw [← hindex] at hh
      rcases tag with g | tag
      · exact False.elim (C.cycleTag_not_raw_gate_input
          hC wireCode gateCode true g hh)
      rcases tag with slot | tag
      · exact False.elim (C.cycleTag_not_fanout_gate_input
          wireCode gateCode true slot hh)
      rcases tag with w | b
      · have hw := (C.taggedCircuit_cycleTrue_mem_nor_inputs_iff
          wireCode gateCode w).1 hh
        exact False.elim (C.sinkNorInputTag_ne_closureRootTag w
          (hw.trans hlast.symm))
      · cases b
        · exact False.elim (C.cycleTag_true_not_first_not_input
            wireCode gateCode hh)
        · exact hindex.symm

/-- Local well-formedness upgrades both closing-cycle gate incidences
to unique ordered consumer ports. -/
theorem taggedCircuit_cycleTag_unique_input_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (b : Bool) :
    ∃! slot : (C.taggedCircuit wireCode gateCode).InputSlot,
      (C.taggedCircuit wireCode gateCode).slotWire slot =
        wireCode (C.cycleTag b) := by
  apply (C.taggedCircuit wireCode gateCode).unique_input_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode (C.cycleTag b))
  cases b
  · exact C.taggedCircuit_cycleFalse_unique_consumer_gate
      hC wireCode gateCode
  · exact C.taggedCircuit_cycleTrue_unique_consumer_gate
      hC wireCode gateCode

end PureCircuit
end FairDivision.FE.Hardness
