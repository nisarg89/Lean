import FairDivision.Computation.Optimization.Flow.BoundedFlowStandardForm

/-!
# Shifting integer lower bounds in a finite network

Subtracting integer lower amounts from a circulation produces a bounded
flow with integer residual vertex supplies. This algebraic equivalence
does not depend on the structure of the network or on its objective.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The integer residual supply induced by fixed lower arc amounts. -/
def integerLowerBoundResidualSupply {V E : Type*}
    [DecidableEq V] [Fintype E]
    (tail head : E → V) (lower : E → ℤ) (v : V) : ℤ :=
  -∑ e : E, directedIncidence tail head v e * lower e

/-- The residual rational amount after lower bounds are removed. -/
def integerLowerBoundResidualFlow {E : Type*}
    (lower : E → ℤ) (F : E → ℚ) (e : E) : ℚ :=
  F e - (lower e : ℚ)

/-- A rational circulation between integer lower and upper bounds. -/
def IntegerLowerBoundCirculationFeasible {V E : Type*}
    [DecidableEq V] [Fintype E]
    (tail head : E → V) (lower : E → ℤ) (cap : E → ℕ)
    (F : E → ℚ) : Prop :=
  (∀ e, (lower e : ℚ) ≤ F e ∧
    F e ≤ (lower e : ℚ) + (cap e : ℚ)) ∧
  ∀ v : V,
    (∑ e : E, directedIncidenceRat tail head v e * F e) = 0

/-- The integer incidence sum casts to the rational incidence sum. -/
private theorem lower_incidence_cast {V E : Type*}
    [DecidableEq V] [Fintype E]
    (tail head : E → V) (lower : E → ℤ) (v : V) :
    ((∑ e : E, directedIncidence tail head v e * lower e : ℤ) : ℚ) =
      ∑ e : E,
        directedIncidenceRat tail head v e * (lower e : ℚ) := by
  simp_rw [directedIncidenceRat_eq_intCast]
  push_cast <;> rfl

/-- The lower-bound shift is an exact equivalence of feasible sets. -/
theorem integerLowerBoundCirculation_iff_boundedFlow {V E : Type*}
    [DecidableEq V] [Fintype E]
    (tail head : E → V) (lower : E → ℤ) (cap : E → ℕ)
    (F : E → ℚ) :
    IntegerLowerBoundCirculationFeasible tail head lower cap F ↔
      BoundedRationalFlowFeasible tail head
        (integerLowerBoundResidualSupply tail head lower) cap
        (integerLowerBoundResidualFlow lower F) := by
  have hsplit (v : V) :
      (∑ e : E, directedIncidenceRat tail head v e *
        integerLowerBoundResidualFlow lower F e) =
      (∑ e : E, directedIncidenceRat tail head v e * F e) -
        (∑ e : E, directedIncidenceRat tail head v e *
          (lower e : ℚ)) := by
    simp [integerLowerBoundResidualFlow, mul_sub,
      Finset.sum_sub_distrib]
  constructor
  · rintro ⟨hbound, hcon⟩
    constructor
    · intro e
      rcases hbound e with ⟨hlo, hhi⟩
      dsimp [integerLowerBoundResidualFlow]
      constructor <;> linarith
    · intro v
      rw [hsplit v, hcon v, ← lower_incidence_cast tail head lower v]
      simp [integerLowerBoundResidualSupply]
  · rintro ⟨hbound, hres⟩
    constructor
    · intro e
      rcases hbound e with ⟨hlo, hhi⟩
      dsimp [integerLowerBoundResidualFlow] at hlo hhi
      constructor <;> linarith
    · intro v
      have hv := hres v
      rw [hsplit v, ← lower_incidence_cast tail head lower v] at hv
      change (∑ e : E,
        directedIncidenceRat tail head v e * F e) -
        ((∑ e : E,
          directedIncidence tail head v e * lower e : ℤ) : ℚ) =
        ((-∑ e : E,
          directedIncidence tail head v e * lower e : ℤ) : ℚ) at hv
      push_cast at hv
      linarith

end FairDivision.Optimization
