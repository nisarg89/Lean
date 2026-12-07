import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerSlotLowerBoundShift
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowIntegralOptimum

/-!
# Integral cost domination for the fixed-sign signed-slot LP

Shift the manuscript's five-arc circulation to a unit-capacity bounded
flow, choose an integral cost-dominating flow, shift back, and project to
the compact item-slot LP. The generic flow theorem maximizes; its cost is
negated here because the compact LP minimizes the negative signed score.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The residual arc cost sums to the compact item-slot LP objective. -/
theorem spernerSlotResidualCost_eq_compact {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (F : SpernerRationalSlotFlow n m) :
    boundedFlowObjective
      (spernerSlotResidualCost v alpha price eps sign) F =
      ∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPCost v alpha price eps sign edge *
          F (.itemSlot edge.1 edge.2) := by
  classical
  unfold boundedFlowObjective
  rw [spernerSlotArc_sum, Fintype.sum_prod_type]
  simp [spernerSlotResidualCost]
  rw [Fintype.sum_prod_type]

/-- Negating all arc costs negates their finite objective. -/
private theorem boundedFlowObjective_neg {E : Type*} [Fintype E]
    (cost f : E → ℚ) :
    boundedFlowObjective (fun e => -cost e) f =
      -boundedFlowObjective cost f := by
  simp [boundedFlowObjective, neg_mul, Finset.sum_neg_distrib]

/-- Every feasible fixed-sign fractional compact LP point is
cost-dominated by a feasible compact point whose item-slot amounts are
integer. This is mathematical existence and asserts no runtime bound. -/
theorem exists_integral_spernerRecordedSlotLP_cost_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (hx : SpernerRecordedSlotLPFeasible sign x) :
    ∃ y : SpernerRecordedSlotLPEdge n m → ℚ,
      SpernerRecordedSlotLPFeasible sign y ∧
      (∀ edge, ∃ z : ℤ, y edge = (z : ℚ)) ∧
      (∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPCost v alpha price eps sign edge * y edge) ≤
      (∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPCost v alpha price eps sign edge * x edge) := by
  classical
  let cost : SpernerSlotArc n m → ℚ :=
    spernerSlotResidualCost v alpha price eps sign
  let F : SpernerRationalSlotFlow n m := spernerRationalSlotFlowOfLP x
  have hF : F.FeasibleForSign sign :=
    spernerRationalSlotFlowOfLP_feasible sign x hx
  have hres : BoundedRationalFlowFeasible
      SpernerSlotArc.tail SpernerSlotArc.head
      (spernerSlotResidualSupply n m)
      (spernerSlotResidualCapacity sign)
      (spernerSlotResidualOfFlow F) :=
    (spernerRationalSlotFlow_feasible_iff_residual sign F).mp hF
  have hcap : ∀ e : SpernerSlotArc n m,
      ((spernerSlotResidualCapacity sign e : ℕ) : ℚ) ≤ 1 := by
    intro e
    cases e <;> simp [spernerSlotResidualCapacity] <;> split_ifs <;> norm_num
  obtain ⟨g, hgfeas, hgintegral, hobj⟩ :=
    exists_integral_bounded_flow_objective_ge
      SpernerSlotArc.tail SpernerSlotArc.head
      (spernerSlotResidualSupply n m)
      (spernerSlotResidualCapacity sign)
      (fun e => -cost e) (spernerSlotResidualOfFlow F)
      hres 1 hcap
  let G : SpernerRationalSlotFlow n m :=
    fun e => g e + (spernerSlotLower n m e : ℚ)
  have hGres : spernerSlotResidualOfFlow G = g := by
    funext e
    simp [G, spernerSlotResidualOfFlow,
      integerLowerBoundResidualFlow]
  have hG : G.FeasibleForSign sign :=
    (spernerRationalSlotFlow_feasible_iff_residual sign G).mpr
      (by simpa only [hGres] using hgfeas)
  let y : SpernerRecordedSlotLPEdge n m → ℚ := G.project
  have hy : SpernerRecordedSlotLPFeasible sign y :=
    spernerRationalSlotFlow_project_feasible sign G hG
  have hyint : ∀ edge, ∃ z : ℤ, y edge = (z : ℚ) := by
    intro edge
    obtain ⟨z, hz⟩ := hgintegral (.itemSlot edge.1 edge.2)
    refine ⟨z, ?_⟩
    simpa [y, G, SpernerRationalSlotFlow.project,
      spernerSlotLower] using hz
  have hneg : -boundedFlowObjective cost (spernerSlotResidualOfFlow F) ≤
      -boundedFlowObjective cost g := by
    simpa only [boundedFlowObjective_neg] using hobj
  have hcost : boundedFlowObjective cost g ≤
      boundedFlowObjective cost (spernerSlotResidualOfFlow F) := by
    linarith
  refine ⟨y, hy, hyint, ?_⟩
  calc
    (∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPCost v alpha price eps sign edge * y edge) =
      boundedFlowObjective cost G := by
        simpa [y, cost, SpernerRationalSlotFlow.project] using
          (spernerSlotResidualCost_eq_compact
            v alpha price eps sign G).symm
    _ = boundedFlowObjective cost g := by
      rw [← spernerSlotResidualCost_shift v alpha price eps sign G]
      exact congrArg (boundedFlowObjective cost) hGres
    _ ≤ boundedFlowObjective cost (spernerSlotResidualOfFlow F) := hcost
    _ = boundedFlowObjective cost F := by
      exact spernerSlotResidualCost_shift v alpha price eps sign F
    _ = (∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPCost v alpha price eps sign edge * x edge) := by
      simpa [F, cost, spernerRationalSlotFlowOfLP] using
        spernerSlotResidualCost_eq_compact v alpha price eps sign F

end FairDivision.FE
