import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorFiniteArray

/-!
# Fresh-wire invariant for a robust comparator sequence

A comparator replaces two distinct current wire references by two
fresh distinct outputs. The unchanged positions retain their previous
references, so the symbolic wire map remains injective. This is the
local invariant needed to show all actual sorter NOR gates have
distinct named inputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Replacing two different positions by two fresh wires preserves
injectivity of the current position-to-wire map. -/
theorem comparatorWireUpdate_injective
    {K wires : ℕ}
    (g : ComparatorStep K)
    (before : Fin K → Fin wires)
    (out : Fin 5 → Fin wires)
    (hbefore : Function.Injective before)
    (hout : out 2 ≠ out 4)
    (hfreshLow : ∀ i, out 2 ≠ before i)
    (hfreshHigh : ∀ i, out 4 ≠ before i) :
    Function.Injective (comparatorWireUpdate g before out) := by
  have hHighLow : g.high ≠ g.low := g.distinct.symm
  intro i j hij
  by_cases hiLow : i = g.low
  · by_cases hjLow : j = g.low
    · exact hiLow.trans hjLow.symm
    · by_cases hjHigh : j = g.high
      · have hbad : out 2 = out 4 := by
          simpa [comparatorWireUpdate, hHighLow,
            hiLow, hjLow, hjHigh] using hij
        exact False.elim (hout hbad)
      · have hbad : out 2 = before j := by
          simpa [comparatorWireUpdate, hHighLow,
            hiLow, hjLow, hjHigh] using hij
        exact False.elim (hfreshLow j hbad)
  · by_cases hiHigh : i = g.high
    · by_cases hjLow : j = g.low
      · have hbad : out 4 = out 2 := by
          simpa [comparatorWireUpdate, hHighLow,
            hiLow, hiHigh, hjLow] using hij
        exact False.elim (hout hbad.symm)
      · by_cases hjHigh : j = g.high
        · exact hiHigh.trans hjHigh.symm
        · have hbad : out 4 = before j := by
            simpa [comparatorWireUpdate, hHighLow,
              hiLow, hiHigh, hjLow, hjHigh] using hij
          exact False.elim (hfreshHigh j hbad)
    · by_cases hjLow : j = g.low
      · have hbad : before i = out 2 := by
          simpa [comparatorWireUpdate, hHighLow,
            hiLow, hiHigh, hjLow] using hij
        exact False.elim (hfreshLow i hbad.symm)
      · by_cases hjHigh : j = g.high
        · have hbad : before i = out 4 := by
            simpa [comparatorWireUpdate, hHighLow,
              hiLow, hiHigh, hjLow, hjHigh] using hij
          exact False.elim (hfreshHigh i hbad.symm)
        · have hsame : before i = before j := by
            simpa [comparatorWireUpdate, hHighLow,
              hiLow, hiHigh, hjLow, hjHigh] using hij
          exact hbefore hsame

/-- Under the same fresh-wire hypotheses, all five actual gates of a
comparator are locally well formed. The three other output wires are
required to be fresh and mutually distinct as well. -/
theorem pureComparatorGate_wellFormed_of_fresh
    {K wires : ℕ}
    (g : ComparatorStep K)
    (before : Fin K → Fin wires)
    (out : Fin 5 → Fin wires)
    (hbefore : Function.Injective before)
    (hout : Function.Injective out)
    (hfresh : ∀ slot i, out slot ≠ before i) :
    ∀ slot : Fin 5,
      (pureComparatorGate (before g.low)
        (before g.high) out slot).WellFormed := by
  apply pureComparatorGate_wellFormed
  · exact hout
  · exact fun h => g.distinct (hbefore h)
  · intro slot
    exact (hfresh slot g.low).symm
  · intro slot
    exact (hfresh slot g.high).symm

end FairDivision.FE.Hardness
