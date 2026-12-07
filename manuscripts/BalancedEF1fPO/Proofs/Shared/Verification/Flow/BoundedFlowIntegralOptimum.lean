import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowBasicFreeIndependent
import FairDivision.Computation.Optimization.Flow.BoundedFlowFreeIntegral

/-!
# Integral cost domination for bounded rational multigraph flows

Every feasible rational flow is cost-dominated by a feasible integral flow
when supplies and capacities are integral. The proof chooses a basic point of
the bounded arc/slack standard-form LP, shows that its free incidence columns
are independent, and applies the finite cut integrality theorem. Distinct
parallel arc identities are preserved throughout.

This theorem is mathematical existence only; it makes no running-time claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A feasible bounded rational flow is cost-dominated by an integral one.
The upper bound `B` is any common bound on the integer arc capacities. -/
theorem exists_integral_bounded_flow_objective_ge
    {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ)
    (cap : E → ℕ) (cost f : E → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap f)
    (B : ℚ) (hcap : ∀ e : E, (cap e : ℚ) ≤ B) :
    ∃ g : E → ℚ,
      BoundedRationalFlowFeasible tail head supply cap g ∧
      (∀ e : E, ∃ z : ℤ, g e = (z : ℚ)) ∧
      boundedFlowObjective cost f ≤ boundedFlowObjective cost g := by
  obtain ⟨x, hx, hbasic, hobj⟩ :=
    exists_basic_bounded_flow_candidate
      tail head supply cap cost f hf B hcap
  let g : E → ℚ := boundedFlowOfStandard x
  refine ⟨g, boundedFlowOfStandard_feasible tail head supply cap x hx,
    ?_, hobj⟩
  exact boundedFlow_integral_of_free_independent
    tail head supply cap g
    (boundedFlowOfStandard_feasible tail head supply cap x hx)
    (boundedFlowBasic_freeArc_independent
      tail head supply cap x hx hbasic)

end FairDivision.FE
