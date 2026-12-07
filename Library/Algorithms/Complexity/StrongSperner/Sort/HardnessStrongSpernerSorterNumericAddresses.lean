import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterNetworkState
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterArray
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Mathlib.Tactic

/-!
# Flat gate and wire addresses of the parallel paper sorter

The physical producer uses coordinate-major, step-major, slot-major
addresses.  These equations identify those arithmetic addresses with
the nested finite tags of the semantic sorter circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterNumericAddresses

open StrongSpernerParallelNumericGateArrays
open StrongSpernerSorterNetworkState
open StrongSpernerSorterScheduleWords

/-- The five fresh wires of a comparator start at this flat offset. -/
def freshWireBase
    (oldWires N K coordinate step : ℕ) : ℕ :=
  oldWires + 5 *
    (paperSorterSteps K * coordinate + step)

/-- The five gate descriptors of the same comparator start at the
analogous gate offset. -/
def sorterGateBase
    (oldGates N K coordinate step : ℕ) : ℕ :=
  oldGates + 5 *
    (paperSorterSteps K * coordinate + step)

theorem parallelSorterFreshWire_numeric
    {oldWires N K : ℕ}
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (slot : Fin 5) :
    (parallelSorterFreshWire
      (oldWires := oldWires)
      coordinate step slot).val =
      freshWireBase oldWires N K
        coordinate.val step.val + slot.val := by
  simp [parallelSorterFreshWire,
    parallelSorterWireCode, freshWireBase,
    finProdFinEquiv_numeric]
  omega

theorem parallelSorterGateCode_numeric
    {oldGates N K : ℕ}
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (slot : Fin 5) :
    (parallelSorterGateCode oldGates N K
      (.inr ((coordinate, step), slot))).val =
      sorterGateBase oldGates N K
        coordinate.val step.val + slot.val := by
  simp [parallelSorterGateCode,
    sorterGateBase, finProdFinEquiv_numeric]
  omega

theorem parallelSorterOutputWire_at
    {oldWires N K : ℕ}
    (hOld : 0 < oldWires)
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (slot : Fin 5) :
    parallelSorterOutputWire hOld
      coordinate step.val slot =
      parallelSorterFreshWire coordinate
        step slot := by
  simp [parallelSorterOutputWire,
    step.isLt]

/-- At a tagged sorter address, the semantic circuit gate is the
five-gate comparator of the current symbolic wire map. -/
theorem parallelSorter_gate_at_step
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K →
      Fin oldWires)
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (slot : Fin 5) :
    let before :=
      parallelSorterBefore labelWire coordinate
    let out :=
      parallelSorterOutputWire hOld coordinate
    let current := wireStateAt
      (paperBitonicSteps K) 0 before
      out step.val
    (parallelSorterRawCircuit hOld
      base labelWire).gate
      (parallelSorterGateCode oldGates N K
        (.inr ((coordinate, step), slot))) =
      pureComparatorGate
        (current (stepAt K step).low)
        (current (stepAt K step).high)
        (out step.val) slot := by
  dsimp
  rw [parallelSorterRawCircuit_sorter_gate]
  have hgate := comparatorNetworkCircuit_gate
    (paperBitonicSteps K)
    (parallelSorterBefore labelWire coordinate)
    (parallelSorterOutputWire hOld coordinate)
    (show Fin (paperBitonicSteps K).length from step) slot
  exact hgate.trans (by
    simpa only [stepAt, Nat.zero_add] using
      congrFun
        (construction_block_at
          (paperBitonicSteps K) 0
          (parallelSorterBefore labelWire coordinate)
          (parallelSorterOutputWire hOld coordinate)
          (⟨step.val, by
            simpa only [paperSorterSteps] using step.isLt⟩ :
            Fin (paperBitonicSteps K).length)) slot)

end StrongSpernerSorterNumericAddresses
end FairDivision.FE.Hardness
