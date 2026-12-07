import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArrayWF
import Mathlib.Tactic

/-!
# Unique producers for the actual Boolean block array

Each base wire keeps its unique original producer. Each fresh Boolean
block wire is produced by exactly the gate at its matching `(g, slot)`
tag. Together with local port well-formedness, this gives the raw
Pure-Circuit promise consumed by the existing fanout compiler.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Wire renaming carries the finite output set by image. -/
theorem PureGate.mapWires_outputs
    {n m : ℕ}
    (f : Fin n → Fin m)
    (gate : PureGate n) :
    (gate.mapWires f).outputs = gate.outputs.image f := by
  cases gate <;>
    simp [PureGate.mapWires, PureGate.outputs,
      Finset.image_insert, Finset.image_singleton]

/-- The output set of a base gate in the expanded array. -/
theorem boolBlockRawCircuit_base_outputs
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (q : Fin baseGates) :
    ((boolBlockRawCircuit base C input zero one).gate
      (boolBlockGateCode baseGates boolGates (.inl q))).outputs =
      (base.gate q).outputs.image
        (fun u => boolBlockWireCode baseWires boolGates (.inl u)) := by
  rw [boolBlockRawCircuit_base_gate, PureGate.mapWires_outputs]

/-- The output set of a Boolean gate at its tagged slot. -/
theorem boolBlockRawCircuit_block_outputs
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (g : Fin boolGates) (slot : Fin 9) :
    ((boolBlockRawCircuit base C input zero one).gate
      (boolBlockGateCode baseGates boolGates (.inr (g, slot)))).outputs =
      {boolBlockWireCode baseWires boolGates (.inr (g, slot))} := by
  rw [boolBlockRawCircuit_block_gate, boolGateBlock_outputs]

/-- The fixed nine-gate construction preserves the unique-producer
promise of any base circuit. -/
theorem boolBlockRawCircuit_producerWellFormed
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (hbase : base.ProducerWellFormed)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (hscoped : C.WellScoped)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires) :
    (boolBlockRawCircuit base C input zero one).ProducerWellFormed := by
  constructor
  · exact boolBlockRawCircuit_locallyWellFormed
      base hbase.1 C hscoped input zero one
  · intro v
    let wireCode := boolBlockWireCode baseWires boolGates
    let gateCode := boolBlockGateCode baseGates boolGates
    rcases hvtag : wireCode.symm v with u | ⟨g, slot⟩
    · have hv : v = wireCode (.inl u) := by
        simpa [hvtag] using
          (wireCode.apply_symm_apply v).symm
      obtain ⟨q, hq, hq_unique⟩ := hbase.2 u
      refine ⟨gateCode (.inl q), ?_, ?_⟩
      · change v ∈ ((boolBlockRawCircuit base C input zero one).gate
          (boolBlockGateCode baseGates boolGates (.inl q))).outputs
        rw [hv, boolBlockRawCircuit_base_outputs]
        exact Finset.mem_image.mpr ⟨u, hq, rfl⟩
      · intro other hother
        rcases htag : gateCode.symm other with q' | ⟨g', slot'⟩
        · have ho : other = gateCode (.inl q') := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, boolBlockRawCircuit_base_outputs] at hother
          obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hother
          have huu : u' = u := by
            have htags : Sum.inl u' = Sum.inl u :=
              wireCode.injective heq
            simpa using htags
          subst u'
          have hqq : q' = q := hq_unique q' hu'
          simp [ho, hqq]
        · have ho : other = gateCode (.inr (g', slot')) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, boolBlockRawCircuit_block_outputs] at hother
          have hbad : Sum.inl u = Sum.inr (g', slot') :=
            wireCode.injective (Finset.mem_singleton.mp hother)
          cases hbad
    · have hv : v = wireCode (.inr (g, slot)) := by
        simpa [hvtag] using
          (wireCode.apply_symm_apply v).symm
      refine ⟨gateCode (.inr (g, slot)), ?_, ?_⟩
      · change v ∈ ((boolBlockRawCircuit base C input zero one).gate
          (boolBlockGateCode baseGates boolGates (.inr (g, slot)))).outputs
        rw [hv, boolBlockRawCircuit_block_outputs]
        exact Finset.mem_singleton.mpr rfl
      · intro other hother
        rcases htag : gateCode.symm other with q | ⟨g', slot'⟩
        · have ho : other = gateCode (.inl q) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, boolBlockRawCircuit_base_outputs] at hother
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hother
          have hbad : Sum.inl u = Sum.inr (g, slot) :=
            wireCode.injective heq
          cases hbad
        · have ho : other = gateCode (.inr (g', slot')) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, boolBlockRawCircuit_block_outputs] at hother
          have htags : Sum.inr (g', slot') = Sum.inr (g, slot) :=
            wireCode.injective ((Finset.mem_singleton.mp hother).symm)
          have hpair : (g', slot') = (g, slot) := by
            simpa using htags
          cases hpair
          simp [ho]

end FairDivision.FE.Hardness
