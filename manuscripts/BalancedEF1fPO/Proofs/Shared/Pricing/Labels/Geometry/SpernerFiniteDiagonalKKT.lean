import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Finite diagonal KKT sufficiency over an ordered field

The already compiled `FE.QuadraticKKT` uses rational `Fin` vectors. The
manuscript's exact rational certificate must also certify optimality after
casting to the real selected dual. This finite-index ordered-field lemma
isolates that one cast obligation without duplicating a second Real-only
proof. The result is mathematical sufficiency; finding the active set and
multipliers remains separate.

This file compiles, and its theorem is included in the focused real KKT axiom audit.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A diagonal finite quadratic with the manuscript's one-half convention. -/
def finiteDiagonalQuadraticObjective
    {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype V]
    (Q c y : V → K) : K :=
  ∑ i : V, (Q i * (y i)^2 / 2 + c i * y i)

/-- Nonnegative diagonal curvature and KKT multipliers certify a global
minimum over any finite rational or real halfspace system `Ay ≥ b`. -/
theorem finiteDiagonalQuadratic_kkt_sufficient
    {K V R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] [Fintype R]
    (Q c : V → K) (A : R → V → K) (b : R → K)
    (y x : V → K) (mu : R → K)
    (hQ : ∀ i, 0 ≤ Q i) (hmu : ∀ r, 0 ≤ mu r)
    (hstation : ∀ i, Q i * y i + c i =
      ∑ r : R, mu r * A r i)
    (hactive : ∀ r, ∑ i : V, A r i * y i = b r)
    (hfeasible : ∀ r, b r ≤ ∑ i : V, A r i * x i) :
    finiteDiagonalQuadraticObjective Q c y ≤
      finiteDiagonalQuadraticObjective Q c x := by
  have hcoord (i : V) :
      (Q i * y i + c i) * (x i - y i) ≤
        (Q i * (x i)^2 / 2 + c i * x i) -
          (Q i * (y i)^2 / 2 + c i * y i) := by
    have hsq : 0 ≤ Q i * (x i - y i)^2 :=
      mul_nonneg (hQ i) (sq_nonneg _)
    nlinarith
  have hsum := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset V)) => hcoord i)
  have hstationSum :
      (∑ i : V, (Q i * y i + c i) * (x i - y i)) =
      ∑ r : R, mu r *
        ((∑ i : V, A r i * x i) -
          (∑ i : V, A r i * y i)) := by
    calc
      (∑ i : V, (Q i * y i + c i) * (x i - y i)) =
          ∑ i : V, ∑ r : R,
            (mu r * A r i) * (x i - y i) := by
            congr 1
            ext i
            rw [hstation i, Finset.sum_mul]
      _ = ∑ r : R, ∑ i : V,
            (mu r * A r i) * (x i - y i) := Finset.sum_comm
      _ = ∑ r : R, mu r *
            ((∑ i : V, A r i * x i) -
              (∑ i : V, A r i * y i)) := by
            congr 1
            ext r
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            congr 1
            ext i
            ring
  have hnonneg :
      0 ≤ ∑ r : R, mu r *
        ((∑ i : V, A r i * x i) -
          (∑ i : V, A r i * y i)) := by
    apply Finset.sum_nonneg
    intro r _
    rw [hactive r]
    exact mul_nonneg (hmu r) (sub_nonneg.mpr (hfeasible r))
  unfold finiteDiagonalQuadraticObjective
  rw [Finset.sum_sub_distrib] at hsum
  rw [hstationSum] at hsum
  linarith

end FairDivision.FE
