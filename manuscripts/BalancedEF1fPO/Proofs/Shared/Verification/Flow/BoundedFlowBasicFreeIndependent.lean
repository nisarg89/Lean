import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowBasic
import FairDivision.Computation.Optimization.Flow.BoundedFlowFixed

/-!
# Free-arc independence of a basic bounded flow

An arc strictly between zero and its capacity has both its amount and its
capacity slack positive. A linear dependence among the incidence columns of
these arcs therefore extends to a standard-form null direction, with the
opposite coefficient on each matching slack column. Basicness kills this
direction. The arc type retains parallel arc identities.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The free arcs of a basic feasible bounded-flow standard-form vector have
linearly independent rational incidence columns. -/
theorem boundedFlowBasic_freeArc_independent {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (x : BoundedFlowColumn E → ℚ)
    (hx : BoundedFlowStandardFeasible tail head supply cap x)
    (hbasic : IsBasicFiniteStandardSolution (boundedFlowMatrix tail head) x) :
    LinearIndependent ℚ
      (fun a : boundedFlowFreeArcs cap (boundedFlowOfStandard x) =>
        fun v : V => directedIncidenceRat tail head v a.1) := by
  classical
  let T : Finset E := boundedFlowFreeArcs cap (boundedFlowOfStandard x)
  change LinearIndependent ℚ
    (fun a : T => fun v : V => directedIncidenceRat tail head v a.1)
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  let g0 : E → ℚ := fun e => if he : e ∈ T then g ⟨e, he⟩ else 0
  let d : BoundedFlowColumn E → ℚ
    | .arc e => g0 e
    | .slack e => -g0 e
  have hsum (v : V) :
      (∑ e : E, directedIncidenceRat tail head v e * g0 e) = 0 := by
    have hv := congrFun hg v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hv
    have hsubtype :
        (∑ e : E, directedIncidenceRat tail head v e * g0 e) =
          ∑ a : T, g a * directedIncidenceRat tail head v a.1 := by
      simpa [g0, mul_comm] using
        (Finset.sum_attach_eq_sum_dite T
          (fun a : T => g a * directedIncidenceRat tail head v a.1)).symm
    rw [hsubtype]
    exact hv
  have hnull : (boundedFlowMatrix tail head).mulVec d = 0 := by
    funext row
    cases row with
    | balance v =>
        change (∑ col : BoundedFlowColumn E,
          boundedFlowStandardA tail head (.balance v) col * d col) = 0
        rw [boundedFlowColumn_sum]
        simpa [boundedFlowStandardA, d] using hsum v
    | capacity e =>
        change (∑ col : BoundedFlowColumn E,
          boundedFlowStandardA tail head (.capacity e) col * d col) = 0
        rw [boundedFlowColumn_sum]
        simp [boundedFlowStandardA, d]
  have hsupport : ∀ col, x col = 0 → d col = 0 := by
    intro col hz
    cases col with
    | arc e =>
        by_cases he : e ∈ T
        · have hpos : 0 < x (.arc e) := by
            exact (Finset.mem_filter.mp he).2.1
          exact (False.elim (ne_of_gt hpos hz))
        · simp [d, g0, he]
    | slack e =>
        by_cases he : e ∈ T
        · have hlt : x (.arc e) < (cap e : ℚ) := by
            exact (Finset.mem_filter.mp he).2.2
          have hcap := hx.2 (.capacity e)
          change (∑ col : BoundedFlowColumn E,
            boundedFlowStandardA tail head (.capacity e) col * x col) =
            (cap e : ℚ) at hcap
          rw [boundedFlowColumn_sum] at hcap
          have hrow : x (.arc e) + x (.slack e) = (cap e : ℚ) := by
            simpa [boundedFlowStandardA] using hcap
          exact (False.elim (by linarith))
        · simp [d, g0, he]
  have hdzero := hbasic d hnull hsupport
  have ha := congrFun hdzero (.arc a.1)
  simpa [d, g0, a.2] using ha

end FairDivision.FE
