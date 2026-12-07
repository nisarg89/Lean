import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorPortInvariant
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterProducerCore

/-!
# Tagged fresh-wire port conditions for all coordinate sorters

Old label wires and all comparator wires have disjoint finite tags.
Within one coordinate, different comparator steps and slots also have
distinct tags. These facts instantiate the recursive network invariant
and prove local port well-formedness of the parallel sorter extension.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Fresh comparator wires are injectively named by coordinate,
step, and local slot. -/
theorem parallelSorterFreshWire_injective
    {oldWires N K : ℕ} :
    Function.Injective
      (fun tag : (Fin N × Fin (paperSorterSteps K)) × Fin 5 =>
        (parallelSorterFreshWire tag.1.1 tag.1.2 tag.2 :
          Fin (oldWires + (N * paperSorterSteps K) * 5))) := by
  intro a b hab
  have h := (parallelSorterWireCode oldWires N K).injective hab
  exact Sum.inr.inj h

/-- An old label wire cannot coincide with any fresh sorter wire. -/
theorem parallelSorterFreshWire_ne_old
    {oldWires N K : ℕ}
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (slot : Fin 5) (old : Fin oldWires) :
    parallelSorterFreshWire coordinate step slot ≠
      (parallelSorterOldWire old :
        Fin (oldWires + (N * paperSorterSteps K) * 5)) := by
  intro h
  have htag := (parallelSorterWireCode oldWires N K).injective h
  cases htag

/-- Distinct in-range comparator steps have disjoint fresh wires. -/
theorem parallelSorterOutputWire_step_separate
    {oldWires N K : ℕ}
    (hOld : 0 < oldWires)
    (coordinate : Fin N)
    (a b : ℕ) (hab : a < b)
    (hb : b < paperSorterSteps K)
    (sa sb : Fin 5) :
    parallelSorterOutputWire (K := K) hOld coordinate a sa ≠
      parallelSorterOutputWire (K := K) hOld coordinate b sb := by
  have ha : a < paperSorterSteps K := by omega
  simp only [parallelSorterOutputWire, dif_pos ha,
    dif_pos hb]
  intro h
  have htag : ((coordinate, (⟨a,ha⟩ : Fin (paperSorterSteps K))),sa) = ((coordinate, (⟨b,hb⟩ : Fin (paperSorterSteps K))),sb) :=
    @parallelSorterFreshWire_injective oldWires N K ((coordinate, ⟨a,ha⟩),sa) ((coordinate, ⟨b,hb⟩),sb) h
  have hstep : (⟨a, ha⟩ : Fin (paperSorterSteps K)) =
      ⟨b, hb⟩ := congrArg (fun p => p.1.2) htag
  exact (Nat.ne_of_lt hab) (congrArg Fin.val hstep)

/-- For every in-range step, its five output wires are distinct. -/
theorem parallelSorterOutputWire_slot_injective
    {oldWires N K : ℕ}
    (hOld : 0 < oldWires)
    (coordinate : Fin N)
    (step : ℕ) (hstep : step < paperSorterSteps K) :
    Function.Injective
      (parallelSorterOutputWire (K := K) hOld coordinate step) := by
  intro a b hab
  simp only [parallelSorterOutputWire, dite_eq_left hstep] at hab
  have htag := @parallelSorterFreshWire_injective oldWires N K ((coordinate,⟨step,hstep⟩),a) ((coordinate,⟨step,hstep⟩),b) hab
  exact congrArg Prod.snd htag

/-- Every in-range fresh output is distinct from every embedded old
wire, including every input label wire. -/
theorem parallelSorterOutputWire_ne_before
    {oldWires N K : ℕ}
    (hOld : 0 < oldWires)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (coordinate : Fin N)
    (step : ℕ) (hstep : step < paperSorterSteps K)
    (slot : Fin 5) (i : Fin K) :
    parallelSorterOutputWire (K := K) hOld coordinate step slot ≠
      parallelSorterBefore labelWire coordinate i := by
  simp only [parallelSorterOutputWire, dif_pos hstep,
    parallelSorterBefore]
  exact parallelSorterFreshWire_ne_old coordinate
    ⟨step, hstep⟩ slot (labelWire coordinate i)

/-- Injective initial label wires give an injective sorter input map. -/
theorem parallelSorterBefore_injective
    {oldWires N K : ℕ}
    (labelWire : Fin N → Fin K → Fin oldWires)
    (coordinate : Fin N)
    (hlabel : Function.Injective (labelWire coordinate)) :
    Function.Injective
      (parallelSorterBefore labelWire coordinate) := by
  intro a b hab
  apply hlabel
  change parallelSorterOldWire (labelWire coordinate a) =
    parallelSorterOldWire (labelWire coordinate b) at hab
  have h := (parallelSorterWireCode oldWires N K).injective hab
  exact Sum.inl.inj h

/-- Every gate of the parallel sorter extension has distinct named
ports when each coordinate's initial label wires are distinct. -/
theorem parallelSorterRawCircuit_locallyWellFormed
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (hbase : ∀ g, (base.gate g).WellFormed)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (hlabel : ∀ coordinate,
      Function.Injective (labelWire coordinate)) :
    ∀ g, ((parallelSorterRawCircuit hOld base labelWire).gate g).WellFormed := by
  intro g
  let gateCode := parallelSorterGateCode oldGates N K
  rcases htag : gateCode.symm g with old |
    ⟨⟨coordinate, step⟩, slot⟩
  · have hg : g = gateCode (.inl old) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    rw [parallelSorterRawCircuit_base_gate]
    apply PureGate.mapWires_wellFormed parallelSorterOldWire
    · intro a b hab
      have h := (parallelSorterWireCode oldWires N K).injective hab
      exact Sum.inl.inj h
    · exact hbase old
  · have hg : g = gateCode
        (.inr ((coordinate, step), slot)) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    rw [parallelSorterRawCircuit_sorter_gate]
    have hlocal := comparatorNetworkCircuit_locallyWellFormed
      (paperBitonicSteps K) (paperSorterSteps K)
      (parallelSorterBefore labelWire coordinate)
      (parallelSorterOutputWire (K := K) hOld coordinate)
      (by rfl)
      (parallelSorterBefore_injective labelWire coordinate
        (hlabel coordinate))
      (parallelSorterOutputWire_slot_injective hOld coordinate)
      (parallelSorterOutputWire_step_separate hOld coordinate)
      (parallelSorterOutputWire_ne_before hOld labelWire coordinate)
    exact hlocal (finProdFinEquiv (step, slot))

end FairDivision.FE.Hardness
