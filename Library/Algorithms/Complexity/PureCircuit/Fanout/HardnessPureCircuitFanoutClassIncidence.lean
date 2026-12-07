import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedNorOutputIncidence

/-!
# Unique consumers of old roots and PURIFY continuations

The finite fanout path consumes each old root and continuation exactly
once: a PURIFY gate reads it, or it is the terminal read by a NOR gate.
The duplicate-free list, disjoint old-wire fibers, and disjoint wire-tag
families give the global unique consumer gate and ordered input port.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- A tag on an old wire's fanout path cannot be an occurrence leaf. -/
theorem fanoutClassTag_ne_leafTag
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag)
    (slot : C.InputSlot) : w ≠ C.leafTag slot := by
  rcases List.mem_cons.mp hw with h | h
  · rw [h]
    simp [oldTag, leafTag]
  · obtain ⟨other, _, ho⟩ := List.mem_map.mp h
    rw [← ho]
    simp [continuationTag, leafTag]

/-- Fanout-path tags have neither closing-cycle tag. -/
theorem fanoutClassTag_ne_cycleTag
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag)
    (b : Bool) : w ≠ C.cycleTag b := by
  rcases List.mem_cons.mp hw with h | h
  · rw [h]
    simp [oldTag, cycleTag]
  · obtain ⟨other, _, ho⟩ := List.mem_map.mp h
    rw [← ho]
    simp [continuationTag, cycleTag]

/-- Fanout-path tags have no sink-NOR output name. -/
theorem fanoutClassTag_ne_sinkNorTag
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag)
    (v : Fin n) : w ≠ C.sinkNorTag v := by
  rcases List.mem_cons.mp hw with h | h
  · rw [h]
    simp [oldTag, sinkNorTag]
  · obtain ⟨other, _, ho⟩ := List.mem_map.mp h
    rw [← ho]
    simp [continuationTag, sinkNorTag]

/-- The NOR accumulator input is in the cycle/NOR-output tag family,
which is disjoint from every old fanout path. -/
theorem fanoutClassTag_ne_sinkNorInputTag
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag)
    (v : Fin n) : w ≠ C.sinkNorInputTag v := by
  intro heq
  rcases List.mem_cons.mp (C.sinkNorInputTag_mem_class v) with hc | hn
  · exact C.fanoutClassTag_ne_cycleTag u w hw true (heq.trans hc)
  · obtain ⟨t, _, ht⟩ := List.mem_map.mp hn
    exact C.fanoutClassTag_ne_sinkNorTag u w hw t (heq.trans ht.symm)

/-- The final NOT reads a tag outside every old fanout path. -/
theorem fanoutClassTag_ne_closureRootTag
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag) :
    w ≠ C.closureRootTag := by
  intro heq
  rcases List.mem_cons.mp C.closureRootTag_mem_class with hc | hn
  · exact C.fanoutClassTag_ne_cycleTag u w hw true (heq.trans hc)
  · obtain ⟨t, _, ht⟩ := List.mem_map.mp hn
    exact C.fanoutClassTag_ne_sinkNorTag u w hw t (heq.trans ht.symm)

/-- The wire read by an occurrence-indexed PURIFY gate identifies that
occurrence globally, even across different old-wire fibers. -/
theorem fanoutInputTag_injective : Function.Injective C.fanoutInputTag := by
  intro s t heq
  by_cases hsource : C.slotWire s = C.slotWire t
  · let u := C.slotWire s
    have hsSlot : s ∈ C.occurrenceList u :=
      (C.mem_occurrenceList_iff u s).2 rfl
    have htSlot : t ∈ C.occurrenceList u :=
      (C.mem_occurrenceList_iff u t).2 hsource.symm
    have hsEdge : (s, C.fanoutInputTag s) ∈
        FanoutPath.edges (C.oldTag u) C.continuationTag
          (C.occurrenceList u) := by
      simpa [u, fanoutInputTag] using
        FanoutPath.inputWire_mem_edges
          (C.oldTag u) C.continuationTag (C.occurrenceList u)
          (C.occurrenceList_nodup u) s hsSlot
    have htInput : C.fanoutInputTag t =
        FanoutPath.inputWire (C.oldTag u) C.continuationTag
          (C.occurrenceList u) t := by
      simp [fanoutInputTag, u, hsource]
    have htEdge : (t, C.fanoutInputTag t) ∈
        FanoutPath.edges (C.oldTag u) C.continuationTag
          (C.occurrenceList u) := by
      rw [htInput]
      exact FanoutPath.inputWire_mem_edges
        (C.oldTag u) C.continuationTag (C.occurrenceList u)
        (C.occurrenceList_nodup u) t htSlot
    have hnodup : ((FanoutPath.edges (C.oldTag u)
        C.continuationTag (C.occurrenceList u)).map Prod.snd).Nodup :=
      (List.nodup_append'.mp (C.fanout_consumer_tags_nodup u)).1
    have hpair := List.inj_on_of_nodup_map hnodup
      hsEdge htEdge (by simpa [heq])
    exact congrArg Prod.fst hpair
  · exact False.elim (C.fanout_tag_classes_disjoint
      (C.slotWire s) (C.slotWire t) hsource
      (C.fanoutInputTag s) (C.fanoutInputTag_mem_class s)
      (by simpa [heq] using C.fanoutInputTag_mem_class t))

/-- Every old root or continuation is read by a PURIFY gate or is the
terminal read by its dedicated NOR gate. -/
theorem fanoutClassTag_path_consumer
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag) :
    (∃ slot : C.InputSlot, C.fanoutInputTag slot = w) ∨
      C.fanoutSinkTag u = w := by
  have hpath : w ∈
      (FanoutPath.edges (C.oldTag u) C.continuationTag
        (C.occurrenceList u)).map Prod.snd ++ [C.fanoutSinkTag u] := by
    simpa [fanoutSinkTag, FanoutPath.edges_inputs_and_terminal] using hw
  rcases List.mem_append.mp hpath with hedge | hterminal
  · obtain ⟨pair, hpair, hp⟩ := List.mem_map.mp hedge
    obtain ⟨slot, input⟩ := pair
    have hinput : input = w := hp
    subst input
    exact Or.inl ⟨slot, C.fanoutInputTag_of_path_edge u slot w hpair⟩
  · have heq : w = C.fanoutSinkTag u := by simpa using hterminal
    exact Or.inr heq.symm

/-- A rewired raw gate reads only occurrence leaves. -/
theorem fanoutClassTag_not_raw_gate_input
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag)
    (g : Fin gates) :
    wireCode w ∉ ((C.taggedCircuit wireCode gateCode).gate
      (gateCode (.inl g))).inputs := by
  intro hmem
  obtain ⟨slot, heq⟩ := C.taggedCircuit_raw_input_is_leaf
    hC wireCode gateCode g (wireCode w) hmem
  exact C.fanoutClassTag_ne_leafTag u w hw slot (wireCode.injective heq)

/-- Among PURIFY gates, a fanout-path wire is read precisely at the
occurrence whose path input carries that tag. -/
theorem taggedCircuit_fanoutClass_mem_purify_inputs_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (w : C.ClosedWireTag) (slot : C.InputSlot) :
    wireCode w ∈ ((C.taggedCircuit wireCode gateCode).gate
      (gateCode (.inr (.inl slot)))).inputs ↔
      w = C.fanoutInputTag slot := by
  rw [C.taggedCircuit_fanout_gate wireCode gateCode slot]
  constructor
  · intro hmem
    exact wireCode.injective (by simpa [PureGate.inputs] using hmem)
  · intro heq
    simp [PureGate.inputs, heq]

/-- A fanout-path wire cannot be a NOR accumulator input, so it can
occur in a NOR gate only as that old wire's terminal sink. -/
theorem taggedCircuit_fanoutClass_mem_nor_inputs_iff
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag)
    (v : Fin n) :
    wireCode w ∈ ((C.taggedCircuit wireCode gateCode).gate
      (gateCode (.inr (.inr (.inl v))))).inputs ↔
      w = C.fanoutSinkTag v := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  constructor
  · intro hmem
    have h : wireCode w = wireCode (C.sinkNorInputTag v) ∨
        wireCode w = wireCode (C.fanoutSinkTag v) := by
      simpa [PureGate.inputs] using hmem
    rcases h with hleft | hright
    · exact False.elim (C.fanoutClassTag_ne_sinkNorInputTag
        u w hw v (wireCode.injective hleft))
    · exact wireCode.injective hright
  · intro heq
    simp [PureGate.inputs, heq]

/-- Neither closing NOT gate reads an old root or continuation. -/
theorem fanoutClassTag_not_closing_not_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag)
    (b : Bool) :
    wireCode w ∉ ((C.taggedCircuit wireCode gateCode).gate
      (gateCode (.inr (.inr (.inr b))))).inputs := by
  cases b
  · rw [C.taggedCircuit_first_not wireCode gateCode]
    intro hmem
    exact C.fanoutClassTag_ne_cycleTag u w hw false
      (wireCode.injective (by simpa [PureGate.inputs] using hmem))
  · rw [C.taggedCircuit_last_not wireCode gateCode]
    intro hmem
    exact C.fanoutClassTag_ne_closureRootTag u w hw
      (wireCode.injective (by simpa [PureGate.inputs] using hmem))

/-- Every wire on an old fanout path has a unique consuming gate in the
full tagged array, including the empty-occurrence terminal case. -/
theorem taggedCircuit_fanoutClass_unique_consumer_gate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode w ∈ ((C.taggedCircuit wireCode gateCode).gate h).inputs := by
  rcases C.fanoutClassTag_path_consumer u w hw with ⟨slot, hslot⟩ | hterminal
  · refine ⟨gateCode (.inr (.inl slot)), ?_, ?_⟩
    · exact (C.taggedCircuit_fanoutClass_mem_purify_inputs_iff
        wireCode gateCode w slot).2 hslot.symm
    · intro h hh
      generalize htag : gateCode.symm h = tag
      have hindex : gateCode tag = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      rw [← hindex] at hh
      rcases tag with g | tag
      · exact False.elim (C.fanoutClassTag_not_raw_gate_input
          hC wireCode gateCode u w hw g hh)
      rcases tag with other | tag
      · have hother := (C.taggedCircuit_fanoutClass_mem_purify_inputs_iff
          wireCode gateCode w other).1 hh
        have hsame : other = slot := C.fanoutInputTag_injective
          (hother.symm.trans hslot.symm)
        subst other
        exact hindex.symm
      rcases tag with v | b
      · have hv := (C.taggedCircuit_fanoutClass_mem_nor_inputs_iff
          wireCode gateCode u w hw v).1 hh
        exact False.elim (C.fanoutSinkTag_ne_fanoutInputTag v slot
          (hv.symm.trans hslot.symm))
      · exact False.elim (C.fanoutClassTag_not_closing_not_input
          wireCode gateCode u w hw b hh)
  · refine ⟨gateCode (.inr (.inr (.inl u))), ?_, ?_⟩
    · exact (C.taggedCircuit_fanoutClass_mem_nor_inputs_iff
        wireCode gateCode u w hw u).2 hterminal.symm
    · intro h hh
      generalize htag : gateCode.symm h = tag
      have hindex : gateCode tag = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      rw [← hindex] at hh
      rcases tag with g | tag
      · exact False.elim (C.fanoutClassTag_not_raw_gate_input
          hC wireCode gateCode u w hw g hh)
      rcases tag with slot | tag
      · have hslot := (C.taggedCircuit_fanoutClass_mem_purify_inputs_iff
          wireCode gateCode w slot).1 hh
        exact False.elim (C.fanoutSinkTag_ne_fanoutInputTag u slot
          (hterminal.trans hslot))
      rcases tag with v | b
      · have hv := (C.taggedCircuit_fanoutClass_mem_nor_inputs_iff
          wireCode gateCode u w hw v).1 hh
        have hsame : v = u := C.fanoutSinkTag_injective
          (hv.symm.trans hterminal.symm)
        subst v
        exact hindex.symm
      · exact False.elim (C.fanoutClassTag_not_closing_not_input
          wireCode gateCode u w hw b hh)

/-- The unique consumer gate yields a unique ordered input port because
all concrete tagged gates have distinct local inputs. -/
theorem taggedCircuit_fanoutClass_unique_input_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (w : C.ClosedWireTag)
    (hw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag) :
    ∃! slot : (C.taggedCircuit wireCode gateCode).InputSlot,
      (C.taggedCircuit wireCode gateCode).slotWire slot = wireCode w := by
  exact (C.taggedCircuit wireCode gateCode).unique_input_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode w)
    (C.taggedCircuit_fanoutClass_unique_consumer_gate
      hC wireCode gateCode u w hw)

end PureCircuit
end FairDivision.FE.Hardness
