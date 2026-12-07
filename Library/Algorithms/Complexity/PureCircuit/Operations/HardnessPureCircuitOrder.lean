import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparator
import Mathlib.Order.Basic

/-!
# The ideal three-value order for the Pure-Circuit sorting stage

The ideal comparator treats `zero < garbage < one`. This order lets a
checked generic sorting-network theorem apply to the paper's ideal values.
The robust gate semantics are handled separately by the comparator invariant.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Numerical rank in the paper's ideal sorting order. -/
def PureValue.sortRank : PureValue → ℕ
  | .zero => 0
  | .garbage => 1
  | .one => 2

theorem PureValue.sortRank_injective :
    Function.Injective PureValue.sortRank := by
  intro a b h
  cases a <;> cases b <;> simp_all [PureValue.sortRank]

instance : LinearOrder PureValue :=
  LinearOrder.lift' PureValue.sortRank PureValue.sortRank_injective

/-- The ideal lower output is precisely minimum in the three-value order. -/
theorem idealMin_eq_min (a b : PureValue) :
    idealMin a b = min a b := by
  cases a <;> cases b <;> decide

/-- The ideal upper output is precisely maximum in the three-value order. -/
theorem idealMax_eq_max (a b : PureValue) :
    idealMax a b = max a b := by
  cases a <;> cases b <;> decide

end FairDivision.FE.Hardness
