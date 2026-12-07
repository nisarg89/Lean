import FairDivision.Computation.Optimization.Flow.BoundedFlowResidualBalance

/-!
# Integrality from independent free-arc incidence columns

This theorem separates the graph cut argument from the LP basic-point
argument. Its hypothesis says only that the arcs strictly between their
bounds have independent incidence columns. A later theorem will derive that
hypothesis for a basic point of the arc/slack standard form.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A bounded rational flow is integral if its free-arc incidence columns
are linearly independent. All fixed arcs have integer endpoint amounts. -/
theorem boundedFlow_integral_of_free_independent {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ)
    (cap : E → ℕ) (f : E → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap f)
    (hind : LinearIndependent ℚ
      (fun a : boundedFlowFreeArcs cap f =>
        fun v : V => directedIncidenceRat tail head v a.1)) :
    ∀ e : E, ∃ z : ℤ, f e = (z : ℚ) := by
  have hfree : ∀ e : E, ∃ z : ℤ,
      boundedFlowFreeAmount cap f e = (z : ℚ) := by
    apply directedIncidenceRat_integral_of_independent_support
      tail head (boundedFlowFreeAmount cap f)
      (boundedFlowResidualSupply tail head supply cap f)
      (boundedFlowFreeArcs cap f) hind
    · intro e he
      simp [boundedFlowFreeAmount, he]
    · exact boundedFlowFreeAmount_balance tail head supply cap f hf
  intro e
  obtain ⟨z, hz⟩ := hfree e
  refine ⟨boundedFlowFixedAmount cap f e + z, ?_⟩
  rw [boundedFlow_fixed_add_free tail head supply cap f hf e, hz]
  push_cast
  ring

end FairDivision.Optimization
