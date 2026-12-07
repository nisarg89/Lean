import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutClassIncidence

/-!
# Unique consumers of occurrence leaves

Each raw input port receives one dedicated PURIFY copy leaf. The raw gate
array reads that leaf at its original ordered port. No other gate class
reads a leaf tag, and the tag remembers the owning raw gate and port.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Strengthened raw-input classification: the leaf read by raw gate `g`
is indexed by one of `g`'s own ordered input ports. -/
theorem taggedCircuit_raw_input_is_own_leaf
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (g : Fin gates) (w : Fin C.fanoutClosedWireCount)
    (hw : w ∈ ((C.taggedCircuit wireCode gateCode).gate
      (gateCode (.inl g))).inputs) :
    ∃ i : Fin (C.gate g).inputArity,
      w = wireCode (C.leafTag ⟨g, i⟩) := by
  rw [C.taggedCircuit_raw_gate wireCode gateCode g] at hw
  have hraw : ∃ u : Fin n, u ∈ (C.gate g).inputs ∧
      w = wireCode (C.copyTag g u) := by
    cases hgate : C.gate g with
    | neg u out =>
        have hwire : w = wireCode (C.copyTag g u) := by
          simpa [hgate, PureGate.rewireInputs, PureGate.inputs] using hw
        exact ⟨u, by simp [PureGate.inputs], hwire⟩
    | nor u v out =>
        have hwire : w = wireCode (C.copyTag g u) ∨
            w = wireCode (C.copyTag g v) := by
          simpa [hgate, PureGate.rewireInputs, PureGate.inputs] using hw
        rcases hwire with hleft | hright
        · exact ⟨u, by simp [PureGate.inputs], hleft⟩
        · exact ⟨v, by simp [PureGate.inputs], hright⟩
    | purify u out₀ out₁ =>
        have hwire : w = wireCode (C.copyTag g u) := by
          simpa [hgate, PureGate.rewireInputs, PureGate.inputs] using hw
        exact ⟨u, by simp [PureGate.inputs], hwire⟩
  obtain ⟨u, hu, hwire⟩ := hraw
  obtain ⟨i, hi⟩ :=
    (PureGate.mem_inputs_iff_inputAt (C.gate g) u).1 hu
  have hcopy : C.copyTag g u = C.leafTag ⟨g, i⟩ := by
    simpa only [hi] using C.copyTag_at_input hC g i
  exact ⟨i, hwire.trans (congrArg wireCode hcopy)⟩

/-- The gate owning an occurrence actually reads its dedicated leaf. -/
theorem taggedCircuit_leaf_mem_own_raw_gate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) :
    wireCode (C.leafTag slot) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl slot.1))).inputs := by
  obtain ⟨g, i⟩ := slot
  rw [C.taggedCircuit_raw_gate wireCode gateCode g]
  have hcopy := C.copyTag_at_input hC g i
  cases hgate : C.gate g with
  | neg u out =>
      have hinput (raw : PureGate n) (hr : raw = .neg u out)
          (k : Fin raw.inputArity) : raw.inputAt k = u := by
        subst raw
        rfl
      have hu : C.copyTag g u = C.leafTag ⟨g, i⟩ := by
        simpa [hinput (C.gate g) hgate] using hcopy
      simp [hgate, PureGate.rewireInputs, PureGate.inputs, hu]
  | nor u v out =>
      have hinput (raw : PureGate n) (hr : raw = .nor u v out)
          (k : Fin raw.inputArity) :
          raw.inputAt k = if k.val = 0 then u else v := by
        subst raw
        rfl
      by_cases hi : i.val = 0
      · have hu : C.copyTag g u = C.leafTag ⟨g, i⟩ := by
          simpa [hinput (C.gate g) hgate, hi] using hcopy
        simp [hgate, PureGate.rewireInputs, PureGate.inputs, hu]
      · have hv : C.copyTag g v = C.leafTag ⟨g, i⟩ := by
          simpa [hinput (C.gate g) hgate, hi] using hcopy
        simp [hgate, PureGate.rewireInputs, PureGate.inputs, hv]
  | purify u out₀ out₁ =>
      have hinput (raw : PureGate n) (hr : raw = .purify u out₀ out₁)
          (k : Fin raw.inputArity) : raw.inputAt k = u := by
        subst raw
        rfl
      have hu : C.copyTag g u = C.leafTag ⟨g, i⟩ := by
        simpa [hinput (C.gate g) hgate] using hcopy
      simp [hgate, PureGate.rewireInputs, PureGate.inputs, hu]

/-- A raw gate reads an occurrence leaf exactly when it owns the
occurrence's gate index. -/
theorem taggedCircuit_leaf_mem_raw_inputs_iff
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) (g : Fin gates) :
    wireCode (C.leafTag slot) ∈
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inl g))).inputs ↔ slot.1 = g := by
  constructor
  · intro hmem
    obtain ⟨i, heq⟩ := C.taggedCircuit_raw_input_is_own_leaf
      hC wireCode gateCode g (wireCode (C.leafTag slot)) hmem
    have hslot : slot = (⟨g, i⟩ : C.InputSlot) :=
      C.leafTag_injective (wireCode.injective heq)
    exact congrArg Sigma.fst hslot
  · intro hg
    cases slot with
    | mk g' i =>
        dsimp at hg
        subst g'
        exact C.taggedCircuit_leaf_mem_own_raw_gate
          hC wireCode gateCode ⟨g, i⟩

/-- Leaves are disjoint from the NOR accumulator's cycle and NOR-output
wire classes. -/
theorem leafTag_ne_sinkNorInputTag
    (slot : C.InputSlot) (v : Fin n) :
    C.leafTag slot ≠ C.sinkNorInputTag v := by
  intro heq
  rcases List.mem_cons.mp (C.sinkNorInputTag_mem_class v) with hc | hn
  · have h : C.leafTag slot = C.cycleTag true := heq.trans hc
    simpa [leafTag, cycleTag] using h
  · obtain ⟨t, _, ht⟩ := List.mem_map.mp hn
    have h : C.leafTag slot = C.sinkNorTag t := heq.trans ht.symm
    simpa [leafTag, sinkNorTag] using h

/-- Leaves cannot be the accumulator read by the final NOT. -/
theorem leafTag_ne_closureRootTag (slot : C.InputSlot) :
    C.leafTag slot ≠ C.closureRootTag := by
  intro heq
  rcases List.mem_cons.mp C.closureRootTag_mem_class with hc | hn
  · have h : C.leafTag slot = C.cycleTag true := heq.trans hc
    simpa [leafTag, cycleTag] using h
  · obtain ⟨t, _, ht⟩ := List.mem_map.mp hn
    have h : C.leafTag slot = C.sinkNorTag t := heq.trans ht.symm
    simpa [leafTag, sinkNorTag] using h

/-- No PURIFY gate reads another occurrence's copy leaf. -/
theorem leafTag_not_fanout_gate_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot other : C.InputSlot) :
    wireCode (C.leafTag slot) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inl other)))).inputs := by
  intro hmem
  have heq := (C.taggedCircuit_fanoutClass_mem_purify_inputs_iff
    wireCode gateCode (C.leafTag slot) other).1 hmem
  exact C.fanoutClassTag_ne_leafTag
    (C.slotWire other) (C.fanoutInputTag other)
    (C.fanoutInputTag_mem_class other) slot heq.symm

/-- A NOR gate reads only an accumulator and an old-wire sink, neither
of which is a dedicated occurrence leaf. -/
theorem leafTag_not_nor_gate_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) (v : Fin n) :
    wireCode (C.leafTag slot) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl v))))).inputs := by
  rw [C.taggedCircuit_sink_gate wireCode gateCode v]
  intro hmem
  have h : wireCode (C.leafTag slot) =
        wireCode (C.sinkNorInputTag v) ∨
      wireCode (C.leafTag slot) =
        wireCode (C.fanoutSinkTag v) := by
    simpa [PureGate.inputs] using hmem
  rcases h with hacc | hsink
  · exact C.leafTag_ne_sinkNorInputTag slot v (wireCode.injective hacc)
  · exact C.fanoutClassTag_ne_leafTag v (C.fanoutSinkTag v)
      (C.fanoutSinkTag_mem_class v) slot (wireCode.injective hsink).symm

/-- Neither closing NOT gate reads an occurrence leaf. -/
theorem leafTag_not_closing_not_input
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) (b : Bool) :
    wireCode (C.leafTag slot) ∉
      ((C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr b))))).inputs := by
  cases b
  · rw [C.taggedCircuit_first_not wireCode gateCode]
    intro hmem
    have heq : C.leafTag slot = C.cycleTag false :=
      wireCode.injective (by simpa [PureGate.inputs] using hmem)
    simpa [leafTag, cycleTag] using heq
  · rw [C.taggedCircuit_last_not wireCode gateCode]
    intro hmem
    exact C.leafTag_ne_closureRootTag slot
      (wireCode.injective (by simpa [PureGate.inputs] using hmem))

/-- Every occurrence leaf is consumed by exactly its owning raw gate. -/
theorem taggedCircuit_leaf_unique_consumer_gate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) :
    ∃! h : Fin C.fanoutClosedGateCount,
      wireCode (C.leafTag slot) ∈
        ((C.taggedCircuit wireCode gateCode).gate h).inputs := by
  refine ⟨gateCode (.inl slot.1), ?_, ?_⟩
  · exact (C.taggedCircuit_leaf_mem_raw_inputs_iff
      hC wireCode gateCode slot slot.1).2 rfl
  · intro h hh
    generalize htag : gateCode.symm h = tag
    have hindex : gateCode tag = h := by
      simpa [htag] using gateCode.apply_symm_apply h
    rw [← hindex] at hh
    rcases tag with g | tag
    · have hg := (C.taggedCircuit_leaf_mem_raw_inputs_iff
        hC wireCode gateCode slot g).1 hh
      subst g
      exact hindex.symm
    rcases tag with other | tag
    · exact False.elim (C.leafTag_not_fanout_gate_input
        wireCode gateCode slot other hh)
    rcases tag with v | b
    · exact False.elim (C.leafTag_not_nor_gate_input
        wireCode gateCode slot v hh)
    · exact False.elim (C.leafTag_not_closing_not_input
        wireCode gateCode slot b hh)

/-- Every occurrence leaf also has exactly one ordered input port. -/
theorem taggedCircuit_leaf_unique_input_port
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) :
    ∃! target : (C.taggedCircuit wireCode gateCode).InputSlot,
      (C.taggedCircuit wireCode gateCode).slotWire target =
        wireCode (C.leafTag slot) := by
  exact (C.taggedCircuit wireCode gateCode).unique_input_port_of_unique_gate
    (C.taggedCircuit_locally_wellFormed hC wireCode gateCode)
    (wireCode (C.leafTag slot))
    (C.taggedCircuit_leaf_unique_consumer_gate hC wireCode gateCode slot)

end PureCircuit
end FairDivision.FE.Hardness
