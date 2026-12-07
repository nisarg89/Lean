import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterPorts

/-!
# Final sorter wires stay away from a protected old wire

Every current wire reference is initially one of the input label
wires. A comparator only changes two references to its own fresh
outputs. Hence a wire distinct from all initial labels and all fresh
comparator outputs cannot become a final sorter output. This is used
for the feedback gate's distinct-input/output port condition.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The comparator recursion cannot introduce a protected wire when
neither its initial references nor its generated outputs use it. -/
theorem comparatorNetworkConstruction_final_ne
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset bound : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (reservedWire : Fin wires)
    (hbound : offset + steps.length ≤ bound)
    (hbefore : ∀ i, before i ≠ reservedWire)
    (hout : ∀ t, offset ≤ t → t < bound →
      ∀ slot, out t slot ≠ reservedWire) :
    ∀ i,
      (comparatorNetworkConstruction
        steps offset before out).2 i ≠ reservedWire := by
  induction steps generalizing offset before with
  | nil =>
      simpa [comparatorNetworkConstruction] using hbefore
  | cons g gs ih =>
      simp only [List.length_cons] at hbound
      have hoff : offset < bound := by omega
      let next := comparatorWireUpdate g before (out offset)
      have hnext : ∀ i, next i ≠ reservedWire := by
        intro i
        by_cases hlow : i = g.low
        · simpa [next, comparatorWireUpdate, hlow] using
            hout offset (le_refl _) hoff 2
        · by_cases hhigh : i = g.high
          · have different : g.high ≠ g.low := by simpa only [hhigh] using hlow
            simpa [next, comparatorWireUpdate, different,
              hlow, hhigh] using
              hout offset (le_refl _) hoff 4
          · simpa [next, comparatorWireUpdate, hlow, hhigh] using hbefore i
      have htail := ih (offset + 1) next (by omega)
        hnext (by
          intro t ht htb slot
          exact hout t (by omega) htb slot)
      simpa [comparatorNetworkConstruction, next] using htail

/-- The actual final sorter output never names a protected old wire
when no input label names it. -/
theorem parallelSorterFinalWire_ne_old
    {oldWires N K : ℕ}
    (hOld : 0 < oldWires)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (coordinate : Fin N)
    (reservedWire : Fin oldWires)
    (hlabel : ∀ copy, labelWire coordinate copy ≠ reservedWire)
    (rank : Fin K) :
    parallelSorterFinalWire hOld labelWire coordinate rank ≠
      parallelSorterOldWire reservedWire := by
  apply comparatorNetworkConstruction_final_ne
    (paperBitonicSteps K) 0 (paperSorterSteps K)
    (parallelSorterBefore labelWire coordinate)
    (parallelSorterOutputWire hOld coordinate)
    (parallelSorterOldWire reservedWire)
    (by simp [paperSorterSteps])
  · intro copy
    have h := hlabel copy
    intro heq
    apply h
    have htag := (parallelSorterWireCode oldWires N K).injective heq
    exact Sum.inl.inj htag
  · intro step _ hstep slot
    exact parallelSorterOutputWire_ne_before hOld
      (fun _ _ => reservedWire) coordinate step hstep slot rank

end FairDivision.FE.Hardness
