import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSortingNetwork
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterArray
import Mathlib.Tactic

/-!
# Ordered numeric comparator schedule for the physical sorter

The two arrays expose the already-checked bitonic network's low and
high wire indices in the exact order used by the finite Pure-Circuit
constructor.  The subsequent RAM stage reads these arrays with one
loop cursor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterScheduleWords

/-- The `step`-th comparator in the checked paper schedule. -/
def stepAt (K : ℕ) (step : Fin (paperSorterSteps K)) :
    ComparatorStep K :=
  (paperBitonicSteps K).get
    ⟨step.val, by
      simpa [paperSorterSteps] using step.isLt⟩

/-- Dense public schedule arrays in comparator order. -/
def lowWords (K : ℕ) : List ℕ :=
  List.ofFn fun step : Fin (paperSorterSteps K) =>
    (stepAt K step).low.val

def highWords (K : ℕ) : List ℕ :=
  List.ofFn fun step : Fin (paperSorterSteps K) =>
    (stepAt K step).high.val

theorem scheduleLengths (K : ℕ) :
    (lowWords K).length = paperSorterSteps K ∧
      (highWords K).length = paperSorterSteps K := by
  simp [lowWords, highWords]

theorem lowWords_at (K : ℕ)
    (step : Fin (paperSorterSteps K)) :
    (lowWords K)[step.val]'(by
      simpa only [(scheduleLengths K).1] using step.isLt) =
      (stepAt K step).low.val := by
  simp [lowWords]

theorem highWords_at (K : ℕ)
    (step : Fin (paperSorterSteps K)) :
    (highWords K)[step.val]'(by
      simpa only [(scheduleLengths K).2] using step.isLt) =
      (stepAt K step).high.val := by
  simp [highWords]

/-- A wire-reference array represents a current symbolic wire map. -/
def wireWords {K wires : ℕ}
    (before : Fin K → Fin wires) : List ℕ :=
  List.ofFn fun i : Fin K => (before i).val

theorem wireWords_length {K wires : ℕ}
    (before : Fin K → Fin wires) :
    (wireWords before).length = K := by
  simp [wireWords]

theorem wireWords_at {K wires : ℕ}
    (before : Fin K → Fin wires)
    (i : Fin K) :
    (wireWords before)[i.val]'(by
      simpa only [wireWords_length] using i.isLt) =
      (before i).val := by
  simp [wireWords]

/-- The ordered comparator schedule has the polynomial bound already
proved for the imported bitonic network. -/
theorem schedule_length_le_cube (K : ℕ) :
    (lowWords K).length ≤ K ^ 3 ∧
      (highWords K).length ≤ K ^ 3 := by
  constructor
  · rw [(scheduleLengths K).1]
    exact paperBitonicSteps_length_le_cube K
  · rw [(scheduleLengths K).2]
    exact paperBitonicSteps_length_le_cube K

end StrongSpernerSorterScheduleWords
end FairDivision.FE.Hardness
