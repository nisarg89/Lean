import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyChainArrayWF
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockProducer
import Mathlib.Tactic

/-!
# Unique producers for all actual PURIFY-chain wires

Every old wire retains its unique base producer. Each chain gate is the
sole producer of its own leaf and continuation tags. This proves that
the concrete purification family can be passed to the existing
raw-to-restricted fanout compiler.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A base gate is retained up to the constructive wire renaming. -/
theorem purifyChainRawCircuit_base_gate
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root : Fin N × Fin M → Fin baseWires)
    (g : Fin baseGates) :
    (purifyChainRawCircuit base root).gate
      (purifyChainGateCode baseGates N M q (.inl g)) =
      (base.gate g).mapWires
        (fun u => purifyChainWireCode baseWires N M q (.inl u)) := by
  simp [purifyChainRawCircuit]

/-- A base gate produces only renamed base wires. -/
theorem purifyChainRawCircuit_base_outputs
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root : Fin N × Fin M → Fin baseWires)
    (g : Fin baseGates) :
    ((purifyChainRawCircuit base root).gate
      (purifyChainGateCode baseGates N M q (.inl g))).outputs =
      (base.gate g).outputs.image
        (fun u => purifyChainWireCode baseWires N M q (.inl u)) := by
  rw [purifyChainRawCircuit_base_gate,
    PureGate.mapWires_outputs]

/-- A new gate produces exactly its own leaf and continuation tags. -/
theorem purifyChainRawCircuit_chain_outputs
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root : Fin N × Fin M → Fin baseWires)
    (i : Fin N × Fin M) (g : Fin q) :
    ((purifyChainRawCircuit base root).gate
      (purifyChainGateCode baseGates N M q (.inr (i, g)))).outputs =
      {purifyChainWireCode baseWires N M q
        (.inr (i, (g, false))),
       purifyChainWireCode baseWires N M q
        (.inr (i, (g, true)))} := by
  rw [purifyChainRawCircuit_gate]
  simp [purifyChainGate, PureGate.outputs,
    purifyChainLeafWire, purifyChainStageWire_succ]

/-- The concrete chain extension preserves the raw producer promise. -/
theorem purifyChainRawCircuit_producerWellFormed
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (hbase : base.ProducerWellFormed)
    (root : Fin N × Fin M → Fin baseWires) :
    (purifyChainRawCircuit (q := q) base root).ProducerWellFormed := by
  constructor
  · exact purifyChainRawCircuit_locallyWellFormed
      base hbase.1 root
  · intro v
    let wireCode := purifyChainWireCode baseWires N M q
    let gateCode := purifyChainGateCode baseGates N M q
    rcases hvtag : wireCode.symm v with u | ⟨i, ⟨g, branch⟩⟩
    · have hv : v = wireCode (.inl u) := by
        simpa [hvtag] using
          (wireCode.apply_symm_apply v).symm
      obtain ⟨h, hh, hunique⟩ := hbase.2 u
      refine ⟨gateCode (.inl h), ?_, ?_⟩
      · change v ∈ ((purifyChainRawCircuit (q := q) base root).gate
          (purifyChainGateCode baseGates N M q (.inl h))).outputs
        rw [hv, purifyChainRawCircuit_base_outputs]
        exact Finset.mem_image.mpr ⟨u, hh, rfl⟩
      · intro other hother
        rcases htag : gateCode.symm other with h' | ⟨j, g'⟩
        · have ho : other = gateCode (.inl h') := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, purifyChainRawCircuit_base_outputs] at hother
          obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hother
          have huu : u' = u := by
            have htags : Sum.inl u' = Sum.inl u :=
              wireCode.injective heq
            simpa using htags
          subst u'
          have hhh : h' = h := hunique h' hu'
          simpa [ho, hhh]
        · have ho : other = gateCode (.inr (j, g')) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, purifyChainRawCircuit_chain_outputs] at hother
          simp only [Finset.mem_insert, Finset.mem_singleton] at hother
          rcases hother with hleft | hright
          · have hbad := wireCode.injective hleft
            cases hbad
          · have hbad := wireCode.injective hright
            cases hbad
    · have hv : v = wireCode (.inr (i, (g, branch))) := by
        simpa [hvtag] using
          (wireCode.apply_symm_apply v).symm
      refine ⟨gateCode (.inr (i, g)), ?_, ?_⟩
      · change v ∈ ((purifyChainRawCircuit (q := q) base root).gate
          (purifyChainGateCode baseGates N M q (.inr (i, g)))).outputs
        rw [hv, purifyChainRawCircuit_chain_outputs]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases branch with
        | false => exact Or.inl rfl
        | true => exact Or.inr rfl
      · intro other hother
        rcases htag : gateCode.symm other with h | ⟨j, g'⟩
        · have ho : other = gateCode (.inl h) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, purifyChainRawCircuit_base_outputs] at hother
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hother
          have hbad := wireCode.injective heq
          cases hbad
        · have ho : other = gateCode (.inr (j, g')) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, purifyChainRawCircuit_chain_outputs] at hother
          simp only [Finset.mem_insert, Finset.mem_singleton] at hother
          have hindex : j = i ∧ g' = g := by
            rcases hother with hleft | hright
            · have htags := wireCode.injective hleft
              have hpair : (i, (g, branch)) = (j, (g', false)) := by
                simpa using htags
              exact ⟨(congrArg Prod.fst hpair).symm,
                (congrArg (fun p => p.2.1) hpair).symm⟩
            · have htags := wireCode.injective hright
              have hpair : (i, (g, branch)) = (j, (g', true)) := by
                simpa using htags
              exact ⟨(congrArg Prod.fst hpair).symm,
                (congrArg (fun p => p.2.1) hpair).symm⟩
          rcases hindex with ⟨rfl, rfl⟩
          simpa [ho]

end FairDivision.FE.Hardness
