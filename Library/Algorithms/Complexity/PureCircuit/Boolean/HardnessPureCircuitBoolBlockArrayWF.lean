import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockLocalWF
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockSemantics
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed
import Mathlib.Tactic

/-!
# Local port well-formedness of the actual tagged Boolean array

The finite sum/product address encoding makes base wires disjoint from
all block wires, and distinct Boolean block indices have disjoint output
wires. The source circuit's backward-reference condition keeps each
block from reading its own outputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every distinguished Boolean-gate output is one of the nine tagged
wires belonging to that same gate. -/
theorem boolBlockGateWire_tag
    {inputs outputs boolGates baseWires : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (g : Fin boolGates) :
    ∃ slot : Fin 9,
      boolBlockGateWire (baseWires := baseWires) C g =
        boolBlockWireCode baseWires boolGates (.inr (g, slot)) := by
  cases hgate : C.gate g with
  | input j =>
      exact ⟨1, by simp [boolBlockGateWire,
        boolGateBlockOutput, hgate]⟩
  | constant b =>
      exact ⟨0, by simp [boolBlockGateWire,
        boolGateBlockOutput, hgate]⟩
  | negate j =>
      exact ⟨0, by simp [boolBlockGateWire,
        boolGateBlockOutput, hgate]⟩
  | conj j k =>
      exact ⟨6, by simp [boolBlockGateWire,
        boolGateBlockOutput, hgate]⟩
  | disj j k =>
      exact ⟨5, by simp [boolBlockGateWire,
        boolGateBlockOutput, hgate]⟩
  | exclusiveOr j k =>
      exact ⟨8, by simp [boolBlockGateWire,
        boolGateBlockOutput, hgate]⟩

/-- Each actual gate in the tagged Boolean array has distinct named
ports. In particular, repeated Boolean source operands are harmless. -/
theorem boolBlockRawCircuit_locallyWellFormed
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (hbase : ∀ q, (base.gate q).WellFormed)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (hscoped : C.WellScoped)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires) :
    ∀ h, ((boolBlockRawCircuit base C input zero one).gate h).WellFormed := by
  intro h
  let wireCode := boolBlockWireCode baseWires boolGates
  let gateCode := boolBlockGateCode baseGates boolGates
  rcases htag : gateCode.symm h with q | ⟨g, slot⟩
  · have hh : gateCode (.inl q) = h := by
      simpa [htag] using gateCode.apply_symm_apply h
    subst h
    rw [boolBlockRawCircuit_base_gate]
    apply PureGate.mapWires_wellFormed
      (fun u => wireCode (.inl u))
    · intro u v huv
      have htag' := wireCode.injective huv
      simpa using htag'
    · exact hbase q
  · have hh : gateCode (.inr (g, slot)) = h := by
      simpa [htag] using gateCode.apply_symm_apply h
    subst h
    rw [boolBlockRawCircuit_block_gate]
    apply boolGateBlock_wellFormed
    · intro s t hst
      have htag' := wireCode.injective hst
      simpa using htag'
    · intro j s hjs
      have htag' := wireCode.injective hjs
      cases htag'
    · intro j hread s hjs
      obtain ⟨t, ht⟩ :=
        boolBlockGateWire_tag (baseWires := baseWires) C j
      rw [ht] at hjs
      have htag' := wireCode.injective hjs
      have hpair : (j, t) = (g, s) := by
        simpa using htag'
      have hjg : j = g := congrArg Prod.fst hpair
      have hjlt := boolGateReads_lt_of_wellScoped
        g (C.gate g) (hscoped g) j hread
      exact (Nat.ne_of_lt hjlt) (congrArg Fin.val hjg)
    · intro s hzs
      have htag' := wireCode.injective hzs
      cases htag'
    · intro s hos
      have htag' := wireCode.injective hos
      cases htag'

end FairDivision.FE.Hardness
