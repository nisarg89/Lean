import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Exact maximum-cost flow optimality certificate

The FE computational label polyhedron stores a fixed integral flow and a
rational dual solution. This lemma proves the weak-duality part of its
soundness using only finite sums. The network construction, integrality,
and polynomial-time flow algorithm are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Rational flow feasibility after subtracting lower bounds. -/
def BoundedFlowFeasible {nodes edges : ℕ}
    (T : Fin nodes → Fin edges → ℚ)
    (b : Fin nodes → ℚ) (cap h : Fin edges → ℚ) : Prop :=
  (∀ a, 0 ≤ h a ∧ h a ≤ cap a) ∧
    ∀ v, ∑ a : Fin edges, T v a * h a = b v

/-- A dual-feasible node-potential/capacity-multiplier pair. -/
def BoundedFlowDualFeasible {nodes edges : ℕ}
    (T : Fin nodes → Fin edges → ℚ)
    (c : Fin edges → ℚ)
    (π : Fin nodes → ℚ) (κ : Fin edges → ℚ) : Prop :=
  (∀ a, 0 ≤ κ a) ∧
    ∀ a, c a ≤ (∑ v : Fin nodes, T v a * π v) + κ a

/-- Primal-dual equality certifies optimality of the fixed flow for the
current rational edge-score vector. -/
theorem boundedFlow_dual_certificate {nodes edges : ℕ}
    (T : Fin nodes → Fin edges → ℚ)
    (b : Fin nodes → ℚ) (cap c hstar : Fin edges → ℚ)
    (π : Fin nodes → ℚ) (κ : Fin edges → ℚ)
    (_hstarFeasible : BoundedFlowFeasible T b cap hstar)
    (hdual : BoundedFlowDualFeasible T c π κ)
    (hequality :
      (∑ v : Fin nodes, b v * π v) +
        (∑ a : Fin edges, cap a * κ a) =
          ∑ a : Fin edges, c a * hstar a) :
    ∀ h : Fin edges → ℚ, BoundedFlowFeasible T b cap h →
      (∑ a : Fin edges, c a * h a) ≤
        ∑ a : Fin edges, c a * hstar a := by
  intro h hfeasible
  have hscore :
      (∑ a : Fin edges, c a * h a) ≤
      ∑ a : Fin edges,
        ((∑ v : Fin nodes, T v a * π v) + κ a) * h a := by
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_right (hdual.2 a) (hfeasible.1 a).1
  have hrearrange :
      (∑ a : Fin edges,
        ((∑ v : Fin nodes, T v a * π v) + κ a) * h a) =
      (∑ v : Fin nodes, b v * π v) +
        (∑ a : Fin edges, κ a * h a) := by
    calc
      _ = (∑ a : Fin edges, ∑ v : Fin nodes,
            (T v a * π v) * h a) +
            (∑ a : Fin edges, κ a * h a) := by
              simp only [add_mul, Finset.sum_add_distrib,
                Finset.sum_mul]
      _ = (∑ v : Fin nodes, ∑ a : Fin edges,
            (T v a * π v) * h a) +
            (∑ a : Fin edges, κ a * h a) := by rw [Finset.sum_comm]
      _ = (∑ v : Fin nodes, b v * π v) +
            (∑ a : Fin edges, κ a * h a) := by
              apply congrArg (fun z : ℚ => z +
                ∑ a : Fin edges, κ a * h a)
              apply Finset.sum_congr rfl
              intro v _
              calc
                (∑ a : Fin edges, (T v a * π v) * h a) =
                    (∑ a : Fin edges, T v a * h a) * π v := by
                      rw [Finset.sum_mul]
                      apply Finset.sum_congr rfl
                      intro a _
                      ring
                _ = b v * π v := by rw [hfeasible.2 v]
  have hcapacity :
      (∑ a : Fin edges, κ a * h a) ≤
        ∑ a : Fin edges, cap a * κ a := by
    apply Finset.sum_le_sum
    intro a _
    have h := mul_le_mul_of_nonneg_left (hfeasible.1 a).2 (hdual.1 a)
    nlinarith
  rw [hrearrange] at hscore
  rw [← hequality]
  linarith

end FairDivision.FE
