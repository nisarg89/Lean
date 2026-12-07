import FairDivision.Computation.Optimization.Flow.BoundedFlowFixed
import FairDivision.Computation.Optimization.Flow.DirectedIncidenceIndependent

/-!
# Integer residual balance after fixing capacity-bound arcs

At a bounded-flow candidate, arcs at zero or integer capacity contribute an
integer amount to each vertex balance. Subtracting those contributions leaves
an integer balance for the free arcs. This prepares the independent-support
cut theorem without assuming integral amounts for free arcs.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Integer vertex balance after the fixed arcs are removed. -/
def boundedFlowResidualSupply {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ)
    (cap : E → ℕ) (f : E → ℚ) (v : V) : ℤ :=
  supply v - ∑ e : E,
    directedIncidence tail head v e * boundedFlowFixedAmount cap f e

/-- The residual free-arc flow retains an integer vertex balance. -/
theorem boundedFlowFreeAmount_balance {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ)
    (cap : E → ℕ) (f : E → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap f)
    (v : V) :
    (∑ e : E, directedIncidenceRat tail head v e *
      boundedFlowFreeAmount cap f e) =
      (boundedFlowResidualSupply tail head supply cap f v : ℚ) := by
  have hsplit (e : E) :
      boundedFlowFreeAmount cap f e =
        f e - (boundedFlowFixedAmount cap f e : ℚ) := by
    have h := boundedFlow_fixed_add_free tail head supply cap f hf e
    linarith
  calc
    (∑ e : E, directedIncidenceRat tail head v e *
        boundedFlowFreeAmount cap f e) =
      ∑ e : E, directedIncidenceRat tail head v e *
        (f e - (boundedFlowFixedAmount cap f e : ℚ)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hsplit e]
    _ = (∑ e : E, directedIncidenceRat tail head v e * f e) -
        ∑ e : E, directedIncidenceRat tail head v e *
          (boundedFlowFixedAmount cap f e : ℚ) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    _ = (supply v : ℚ) -
        (∑ e : E,
          directedIncidence tail head v e *
            boundedFlowFixedAmount cap f e : ℤ) := by
      rw [hf.2 v]
      push_cast
      simp only [directedIncidenceRat_eq_intCast]
    _ = (boundedFlowResidualSupply tail head supply cap f v : ℚ) := by
      simp [boundedFlowResidualSupply]

end FairDivision.Optimization
