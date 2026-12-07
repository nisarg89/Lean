import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterArray

/-!
# Sorted values from the concrete parallel sorter array

Restricting a satisfying assignment of the full finite array to one
coordinate's five-gate blocks gives a solution of the already proved
comparator-network circuit. The paper's zero-prefix and one-suffix
properties then hold for its actual final wire references. The old
source gates remain satisfied on their embedded wire values.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The embedded old-wire values satisfy every old base gate. -/
theorem parallelSorterRawCircuit_base_solution
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (value : Fin
      (oldWires + (N * paperSorterSteps K) * 5) → PureValue)
    (hvalue : (parallelSorterRawCircuit hOld base labelWire).IsSolution value) :
    base.IsSolution (fun u => value (parallelSorterOldWire u)) := by
  intro old
  have hgate := hvalue
    (parallelSorterGateCode oldGates N K (.inl old))
  rw [parallelSorterRawCircuit_base_gate] at hgate
  exact (PureGate.mapWires_satisfied
    parallelSorterOldWire value (base.gate old)).mp hgate

/-- One coordinate's comparator-network array is a literal subarray
of the full parallel sorter. -/
theorem parallelSorterRawCircuit_coordinate_solution
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (value : Fin
      (oldWires + (N * paperSorterSteps K) * 5) → PureValue)
    (hvalue : (parallelSorterRawCircuit hOld base labelWire).IsSolution value)
    (coordinate : Fin N) :
    (comparatorNetworkCircuit
      (paperBitonicSteps K)
      (parallelSorterBefore labelWire coordinate)
      (parallelSorterOutputWire hOld coordinate)).IsSolution value := by
  intro gate
  let index : Fin (paperSorterSteps K) × Fin 5 :=
    finProdFinEquiv.symm gate
  have hfull := hvalue
    (parallelSorterGateCode oldGates N K
      (.inr ((coordinate, index.1), index.2)))
  rw [parallelSorterRawCircuit_sorter_gate] at hfull
  have hindex : finProdFinEquiv (index.1, index.2) = gate := by
    rw [Prod.mk.eta]
    exact finProdFinEquiv.apply_symm_apply gate
  exact (congrArg
    (fun address : Fin ((paperBitonicSteps K).length * 5) =>
      ((comparatorNetworkCircuit
        (paperBitonicSteps K)
        (parallelSorterBefore labelWire coordinate)
        (parallelSorterOutputWire hOld coordinate)).gate address).IsSatisfied value)
    hindex).mp hfull

/-- Every coordinate's actual network yields the manuscript's
zero-prefix and one-suffix facts. -/
theorem parallelSorterRawCircuit_sorted
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (value : Fin
      (oldWires + (N * paperSorterSteps K) * 5) → PureValue)
    (hvalue : (parallelSorterRawCircuit hOld base labelWire).IsSolution value)
    (coordinate : Fin N) :
    (∀ rank : Fin K,
      rank.val <
        (Finset.univ.filter
          (fun copy : Fin K =>
            value (parallelSorterBefore labelWire coordinate copy) =
              .zero)).card →
      value (parallelSorterFinalWire
        hOld labelWire coordinate rank) = .zero) ∧
    (∀ rank : Fin K,
      K -
        (Finset.univ.filter
          (fun copy : Fin K =>
            value (parallelSorterBefore labelWire coordinate copy) =
              .one)).card ≤ rank.val →
      value (parallelSorterFinalWire
        hOld labelWire coordinate rank) = .one) := by
  have hcoordinate :=
    parallelSorterRawCircuit_coordinate_solution
      hOld base labelWire value hvalue coordinate
  have hsorted := paperBitonicCircuit_correct
    (parallelSorterBefore labelWire coordinate)
    (parallelSorterOutputWire hOld coordinate)
    value hcoordinate
  exact hsorted.2

end FairDivision.FE.Hardness
