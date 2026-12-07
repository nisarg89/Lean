import FairDivision.Computation.Optimization.Flow.BoundedFlowStandardForm

/-!
# Fixed and free arcs of a bounded rational flow

At a feasible point with integer capacities, each arc outside the strict
interior of its capacity interval has amount exactly zero or capacity.
Those arcs can be shifted into integer vertex supplies before applying the
independent-support cut theorem to the remaining free arcs.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Arcs strictly between their lower and upper capacity bounds. -/
def boundedFlowFreeArcs {E : Type*} [Fintype E]
    (cap : E → ℕ) (f : E → ℚ) : Finset E :=
  Finset.univ.filter (fun e => 0 < f e ∧ f e < (cap e : ℚ))

/-- A feasible arc outside the free set is at an endpoint of its interval. -/
theorem boundedFlow_eq_bound_of_not_free {V E : Type*}
    [DecidableEq V] [Fintype E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (f : E → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap f)
    (e : E) (he : e ∉ boundedFlowFreeArcs cap f) :
    f e = 0 ∨ f e = (cap e : ℚ) := by
  have hnot : ¬ (0 < f e ∧ f e < (cap e : ℚ)) := by
    simpa [boundedFlowFreeArcs] using he
  by_cases hpos : 0 < f e
  · right
    have hnlt : ¬ f e < (cap e : ℚ) := fun h => hnot ⟨hpos, h⟩
    exact le_antisymm (hf.1 e).2 (le_of_not_gt hnlt)
  · left
    exact le_antisymm (le_of_not_gt hpos) (hf.1 e).1

/-- Integer amount of an arc fixed at zero or at its capacity; free arcs
are represented by zero here. -/
def boundedFlowFixedAmount {E : Type*} [Fintype E] [DecidableEq E]
    (cap : E → ℕ) (f : E → ℚ) (e : E) : ℤ :=
  if e ∈ boundedFlowFreeArcs cap f then 0 else
    if f e = 0 then 0 else cap e

/-- Amount of an arc strictly inside its capacity interval, or zero for a
fixed arc. -/
def boundedFlowFreeAmount {E : Type*} [Fintype E] [DecidableEq E]
    (cap : E → ℕ) (f : E → ℚ) (e : E) : ℚ :=
  if e ∈ boundedFlowFreeArcs cap f then f e else 0

/-- A feasible flow splits into integer fixed amounts and the residual
free-arc flow. -/
theorem boundedFlow_fixed_add_free {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (f : E → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap f)
    (e : E) :
    f e = (boundedFlowFixedAmount cap f e : ℚ) +
      boundedFlowFreeAmount cap f e := by
  classical
  by_cases he : e ∈ boundedFlowFreeArcs cap f
  · have hpos : f e ≠ 0 :=
      ne_of_gt (Finset.mem_filter.mp he).2.1
    simp [boundedFlowFixedAmount, boundedFlowFreeAmount, he, hpos]
  · rcases boundedFlow_eq_bound_of_not_free tail head supply cap f hf e he
      with hz | hcap
    · simp [boundedFlowFixedAmount, boundedFlowFreeAmount, he, hz]
    · by_cases hz : f e = 0
      · simp [boundedFlowFixedAmount, boundedFlowFreeAmount, he, hz]
      · simp [boundedFlowFixedAmount, boundedFlowFreeAmount, he, hz, hcap]

end FairDivision.Optimization
