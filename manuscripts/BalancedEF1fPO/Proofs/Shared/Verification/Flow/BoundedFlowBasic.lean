import FairDivision.Computation.Optimization.Flow.BoundedFlowStandardForm
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormFiniteBoundedBasic

/-!
# Basic candidates for bounded rational multigraph flows

The existing generic bounded-basic LP theorem is applied to the arc/slack
standard form. This turns each feasible candidate into a basic candidate
with at least as high an objective. No global optimum-attainment theorem
or polynomial-time solver is used here.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The bounded-flow equality matrix as a Mathlib matrix. -/
def boundedFlowMatrix {V E : Type*} [DecidableEq V] [DecidableEq E]
    (tail head : E → V) :
    Matrix (BoundedFlowRow V E) (BoundedFlowColumn E) ℚ :=
  boundedFlowStandardA tail head

/-- The explicit rowwise standard form is the finite-index LP interface. -/
theorem boundedFlowStandardFeasible_iff_finite {V E : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (x : BoundedFlowColumn E → ℚ) :
    BoundedFlowStandardFeasible tail head supply cap x ↔
      FiniteStandardFeasible (boundedFlowMatrix tail head)
        (boundedFlowStandardB supply cap) x := by
  constructor
  · rintro ⟨hnonneg, hrows⟩
    refine ⟨hnonneg, ?_⟩
    funext row
    exact hrows row
  · rintro ⟨hnonneg, hmatrix⟩
    refine ⟨hnonneg, ?_⟩
    intro row
    exact congrFun hmatrix row

/-- Each standard-form arc or slack coordinate is bounded by any common
upper bound on all capacities. -/
theorem boundedFlowStandard_coordinate_le {V E : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (B : ℚ) (hcap : ∀ e : E, (cap e : ℚ) ≤ B)
    (x : BoundedFlowColumn E → ℚ)
    (hx : BoundedFlowStandardFeasible tail head supply cap x) :
    ∀ col, x col ≤ B := by
  classical
  intro col
  cases col with
  | arc e =>
      have hflow := boundedFlowOfStandard_feasible tail head supply cap x hx
      exact ((hflow.1 e).2).trans (hcap e)
  | slack e =>
      have hrow := hx.2 (.capacity e)
      change (∑ col : BoundedFlowColumn E,
        boundedFlowStandardA tail head (.capacity e) col * x col) =
        (cap e : ℚ) at hrow
      rw [boundedFlowColumn_sum] at hrow
      have hsum : x (.arc e) + x (.slack e) = (cap e : ℚ) := by
        simpa [boundedFlowStandardA] using hrow
      have harc := hx.1 (.arc e)
      change 0 ≤ x (.arc e) at harc
      have : x (.slack e) ≤ (cap e : ℚ) := by linarith
      exact this.trans (hcap e)

/-- For each bounded rational flow candidate there is a basic standard-form
flow candidate with no smaller cost. The subsequent cut proof will make
that candidate integral. -/
theorem exists_basic_bounded_flow_candidate {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (cost f : E → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap f)
    (B : ℚ) (hcap : ∀ e : E, (cap e : ℚ) ≤ B) :
    ∃ x : BoundedFlowColumn E → ℚ,
      BoundedFlowStandardFeasible tail head supply cap x ∧
      IsBasicFiniteStandardSolution (boundedFlowMatrix tail head) x ∧
      boundedFlowObjective cost f ≤
        boundedFlowObjective cost (boundedFlowOfStandard x) := by
  let y := boundedFlowStandardOfFlow cap f
  have hy : FiniteStandardFeasible (boundedFlowMatrix tail head)
      (boundedFlowStandardB supply cap) y :=
    (boundedFlowStandardFeasible_iff_finite tail head supply cap y).mp
      (boundedFlowStandardOfFlow_feasible tail head supply cap f hf)
  have hbounded : ∀ z : BoundedFlowColumn E → ℚ,
      FiniteStandardFeasible (boundedFlowMatrix tail head)
        (boundedFlowStandardB supply cap) z → ∀ col, z col ≤ B := by
    intro z hz
    exact boundedFlowStandard_coordinate_le tail head supply cap B hcap z
      ((boundedFlowStandardFeasible_iff_finite tail head supply cap z).mpr hz)
  obtain ⟨x, hx, hbasic, hcost⟩ :=
    exists_basic_finite_standard_solution_objective_ge_of_bounded
      (boundedFlowMatrix tail head) (boundedFlowStandardB supply cap)
      (boundedFlowStandardCost cost) y hy B hbounded
  refine ⟨x,
    (boundedFlowStandardFeasible_iff_finite tail head supply cap x).mpr hx,
    hbasic, ?_⟩
  change (∑ col : BoundedFlowColumn E,
      boundedFlowStandardCost cost col * y col) ≤
    (∑ col : BoundedFlowColumn E,
      boundedFlowStandardCost cost col * x col) at hcost
  rw [boundedFlowStandard_cost cost y,
    boundedFlowStandard_cost cost x] at hcost
  simpa [y, boundedFlowOfStandard_ofFlow] using hcost

end FairDivision.FE
