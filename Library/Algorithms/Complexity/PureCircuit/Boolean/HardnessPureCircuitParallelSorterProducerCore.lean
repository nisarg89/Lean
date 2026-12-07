import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterArray
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockProducer

/-!
# Unique producers in the tagged parallel sorter array

The sorter extension has an old-gate tag and one fresh gate and wire
tag for each comparator slot. This finite incidence argument isolates
the exact local claims about comparator ports and output wires that
the network construction must supply.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The sorter extension's old gate produces exactly the embedded old
output set. -/
theorem parallelSorterRawCircuit_base_outputs
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (g : Fin oldGates) :
    ((parallelSorterRawCircuit hOld base labelWire).gate
      (parallelSorterGateCode oldGates N K (.inl g))).outputs =
      (base.gate g).outputs.image parallelSorterOldWire := by
  rw [parallelSorterRawCircuit_base_gate,
    PureGate.mapWires_outputs]

/-- Exact fresh output tags and local port conditions suffice to
preserve the one-producer promise after appending all sorters. -/
theorem parallelSorterRawCircuit_producerWellFormed_of_ports
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (hbase : base.ProducerWellFormed)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (hlocal : ∀ g,
      ((parallelSorterRawCircuit hOld base labelWire).gate g).WellFormed)
    (hnewOutputs : ∀ coordinate : Fin N,
      ∀ step : Fin (paperSorterSteps K), ∀ slot : Fin 5,
      ((parallelSorterRawCircuit hOld base labelWire).gate
        (parallelSorterGateCode oldGates N K
          (.inr ((coordinate, step), slot)))).outputs =
        {parallelSorterFreshWire coordinate step slot}) :
    (parallelSorterRawCircuit hOld base labelWire).ProducerWellFormed := by
  constructor
  · exact hlocal
  · intro v
    let wireCode := parallelSorterWireCode oldWires N K
    let gateCode := parallelSorterGateCode oldGates N K
    rcases hvtag : wireCode.symm v with u | ⟨⟨coordinate, step⟩, slot⟩
    · have hv : v = wireCode (.inl u) := by
        simpa [hvtag] using (wireCode.apply_symm_apply v).symm
      obtain ⟨g, hg, hunique⟩ := hbase.2 u
      refine ⟨gateCode (.inl g), ?_, ?_⟩
      · change v ∈ ((parallelSorterRawCircuit hOld base labelWire).gate
          (parallelSorterGateCode oldGates N K (.inl g))).outputs
        rw [hv, parallelSorterRawCircuit_base_outputs]
        exact Finset.mem_image.mpr ⟨u, hg, rfl⟩
      · intro other hother
        rcases htag : gateCode.symm other with g' |
          ⟨⟨coordinate', step'⟩, slot'⟩
        · have ho : other = gateCode (.inl g') := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv,
            parallelSorterRawCircuit_base_outputs] at hother
          obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hother
          have huu : u' = u := by
            have htags : Sum.inl u' = Sum.inl u :=
              wireCode.injective heq
            simpa using htags
          subst u'
          have hgg : g' = g := hunique g' hu'
          simpa [ho, hgg]
        · have ho : other = gateCode
              (.inr ((coordinate', step'), slot')) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, hnewOutputs] at hother
          have hbad : Sum.inl u =
              Sum.inr ((coordinate', step'), slot') :=
            wireCode.injective
              (Finset.mem_singleton.mp hother)
          cases hbad
    · have hv : v = wireCode
          (.inr ((coordinate, step), slot)) := by
        simpa [hvtag] using
          (wireCode.apply_symm_apply v).symm
      refine ⟨gateCode (.inr ((coordinate, step), slot)), ?_, ?_⟩
      · change v ∈ ((parallelSorterRawCircuit hOld base labelWire).gate
          (parallelSorterGateCode oldGates N K
            (.inr ((coordinate, step), slot)))).outputs
        rw [hv, hnewOutputs]
        exact Finset.mem_singleton.mpr rfl
      · intro other hother
        rcases htag : gateCode.symm other with g |
          ⟨⟨coordinate', step'⟩, slot'⟩
        · have ho : other = gateCode (.inl g) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv,
            parallelSorterRawCircuit_base_outputs] at hother
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hother
          have hbad : Sum.inl u =
              Sum.inr ((coordinate, step), slot) :=
            wireCode.injective heq
          cases hbad
        · have ho : other = gateCode
              (.inr ((coordinate', step'), slot')) := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, hnewOutputs] at hother
          have htags :
              Sum.inr ((coordinate', step'), slot') =
                Sum.inr ((coordinate, step), slot) :=
            (wireCode.injective
              (Finset.mem_singleton.mp hother)).symm
          have hpair :
              ((coordinate', step'), slot') =
                ((coordinate, step), slot) := by
            simpa using htags
          cases hpair
          simpa [ho]

end FairDivision.FE.Hardness
