import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitNetworkInvariant
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOrder

/-!
# Ideal comparator execution in min/max form

This separates the paper's three-valued circuit invariant from the concrete
fixed sorting-network library. A network bridge will identify each external
comparator with this `ComparatorStep` representation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The ideal comparator update is the ordinary min/max comparator on the
three-value sorting order. -/
theorem ComparatorStep.idealStep_eq_minMax {K : ℕ}
    (g : ComparatorStep K) (x : Fin K → PureValue) :
    g.idealStep x = fun i =>
      if i = g.low then min (x g.low) (x g.high)
      else if i = g.high then max (x g.low) (x g.high)
      else x i := by
  classical
  funext i
  by_cases hlo : i = g.low
  · subst i
    simp [ComparatorStep.idealStep, idealMin_eq_min, g.distinct]
  by_cases hhi : i = g.high
  · subst i
    simp [ComparatorStep.idealStep, idealMax_eq_max, hlo]
  simp [ComparatorStep.idealStep, hlo, hhi]

end FairDivision.FE.Hardness
