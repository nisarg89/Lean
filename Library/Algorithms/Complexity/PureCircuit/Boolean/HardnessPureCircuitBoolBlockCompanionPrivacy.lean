import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArrayWF
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitGateSupportMap
import Mathlib.Tactic

/-!
# Companion privacy through a nine-gate Boolean simulator

A Boolean block reads only its selected input wire, earlier Boolean
block outputs, or the two named constants. It writes only its nine
fresh output wires. Thus any protected old wire distinct from those
inputs and constants remains absent from every new block gate.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A protected wire is absent from every gate of a Boolean block if
it is absent from all external arguments and fresh outputs. -/
theorem boolGateBlock_avoids_wire
    {inputs gates wires : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one protectedWire : Fin wires)
    (out : Fin 9 → Fin wires)
    (hinput : ∀ j, input j ≠ protectedWire)
    (hprevious : ∀ j, previous j ≠ protectedWire)
    (hzero : zero ≠ protectedWire)
    (hone : one ≠ protectedWire)
    (hout : ∀ slot, out slot ≠ protectedWire)
    (slot : Fin 9) :
    protectedWire ∉
      (boolGateBlock gate input previous zero one out slot).inputs ∪
      (boolGateBlock gate input previous zero one out slot).outputs := by
  have hinputRev (j : Fin inputs) : protectedWire ≠ input j :=
    (hinput j).symm
  have hpreviousRev (j : Fin gates) : protectedWire ≠ previous j :=
    (hprevious j).symm
  have hzeroRev : protectedWire ≠ zero := hzero.symm
  have honeRev : protectedWire ≠ one := hone.symm
  have houtRev (t : Fin 9) : protectedWire ≠ out t := (hout t).symm
  cases gate with
  | input j =>
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.inputs,
          PureGate.outputs, hinput, hprevious, hzero, hone,
          hout, hinputRev, hpreviousRev, hzeroRev, honeRev, houtRev]
  | constant b =>
      cases b <;> fin_cases slot <;>
        simp [boolGateBlock, PureGate.inputs,
          PureGate.outputs, hinput, hprevious, hzero, hone,
          hout, hinputRev, hpreviousRev, hzeroRev, honeRev, houtRev]
  | negate j =>
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.inputs,
          PureGate.outputs, hinput, hprevious, hzero, hone,
          hout, hinputRev, hpreviousRev, hzeroRev, honeRev, houtRev]
  | conj j k =>
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.inputs,
          PureGate.outputs, hinput, hprevious, hzero, hone,
          hout, hinputRev, hpreviousRev, hzeroRev, honeRev, houtRev]
  | disj j k =>
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.inputs,
          PureGate.outputs, hinput, hprevious, hzero, hone,
          hout, hinputRev, hpreviousRev, hzeroRev, honeRev, houtRev]
  | exclusiveOr j k =>
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.inputs,
          PureGate.outputs, hinput, hprevious, hzero, hone,
          hout, hinputRev, hpreviousRev, hzeroRev, honeRev, houtRev]

/-- An old wire embedded through the Boolean-block sum code differs
from every fresh block wire. -/
theorem boolBlockOldWire_ne_fresh
    {baseWires boolGates : ℕ}
    (old : Fin baseWires)
    (g : Fin boolGates) (slot : Fin 9) :
    boolBlockWireCode baseWires boolGates (.inl old) ≠
      boolBlockWireCode baseWires boolGates
        (.inr (g, slot)) := by
  intro h
  have htag := (boolBlockWireCode baseWires boolGates).injective h
  cases htag

/-- Any two-gate companion privacy property of an old circuit is
preserved by appending the nine-gate Boolean simulator, provided the
selected input and constant wires are not companions. -/
theorem boolBlockRawCircuit_companion_private
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (B : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    {α : Type*}
    (companion : α → Fin baseWires)
    (rootGate companionGate : α → Fin baseGates)
    (hbase : ∀ i g,
      companion i ∈ (base.gate g).inputs ∪
        (base.gate g).outputs →
      g = rootGate i ∨ g = companionGate i)
    (hinput : ∀ i j, input j ≠ companion i)
    (hzero : ∀ i, zero ≠ companion i)
    (hone : ∀ i, one ≠ companion i)
    (i : α)
    (g : Fin (baseGates + boolGates * 9))
    (hmem : boolBlockWireCode baseWires boolGates
        (.inl (companion i)) ∈
      ((boolBlockRawCircuit base B input zero one).gate g).inputs ∪
      ((boolBlockRawCircuit base B input zero one).gate g).outputs) :
    g = boolBlockGateCode baseGates boolGates
        (.inl (rootGate i)) ∨
      g = boolBlockGateCode baseGates boolGates
        (.inl (companionGate i)) := by
  let gateCode := boolBlockGateCode baseGates boolGates
  let wireCode := boolBlockWireCode baseWires boolGates
  rcases htag : gateCode.symm g with old | ⟨j, slot⟩
  · have hg : g = gateCode (.inl old) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    rw [boolBlockRawCircuit_base_gate] at hmem
    have hOld : companion i ∈
        (base.gate old).inputs ∪ (base.gate old).outputs := by
      apply (PureGate.mem_mapWires_support_iff
        (fun u => wireCode (.inl u))
        (by
          intro a b hab
          have h := wireCode.injective hab
          exact Sum.inl.inj h)
        (base.gate old) (companion i)).1
      exact hmem
    rcases hbase i old hOld with hroot | hcomp
    · exact Or.inl (by simp [hroot, gateCode])
    · exact Or.inr (by simp [hcomp, gateCode])
  · have hg : g = gateCode (.inr (j, slot)) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    rw [boolBlockRawCircuit_block_gate] at hmem
    have havoid := boolGateBlock_avoids_wire
      (B.gate j)
      (fun k => wireCode (.inl (input k)))
      (boolBlockGateWire B)
      (wireCode (.inl zero))
      (wireCode (.inl one))
      (wireCode (.inl (companion i)))
      (fun t => wireCode (.inr (j, t)))
      (by
        intro k h
        have htag := wireCode.injective h
        exact hinput i k (Sum.inl.inj htag))
      (by
        intro k
        obtain ⟨t, ht⟩ :=
          boolBlockGateWire_tag (baseWires := baseWires) B k
        rw [ht]
        exact (boolBlockOldWire_ne_fresh
          (companion i) k t).symm)
      (by
        intro h
        have htag := wireCode.injective h
        exact hzero i (Sum.inl.inj htag))
      (by
        intro h
        have htag := wireCode.injective h
        exact hone i (Sum.inl.inj htag))
      (fun t => (boolBlockOldWire_ne_fresh
        (companion i) j t).symm)
      slot
    exact False.elim (havoid hmem)

end FairDivision.FE.Hardness
