import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Exact KKT certificate for the regularized FE dual

The manuscript's witness polyhedron stores an active-set multiplier. This
lemma proves its sufficiency for a diagonal convex rational quadratic
program. It is independent of how an exact minimizer is computed.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Diagonal rational quadratic objective, with the factor one-half used
in the paper's matrix notation. -/
def diagonalQuadraticObjective {d : ℕ}
    (Q c y : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, (Q i * (y i)^2 / 2 + c i * y i)

/-- Active-set KKT conditions certify global optimality whenever the
diagonal quadratic coefficients and multipliers are nonnegative. -/
theorem diagonalQuadratic_kkt_sufficient {d k : ℕ}
    (Q c : Fin d → ℚ) (A : Fin k → Fin d → ℚ)
    (b : Fin k → ℚ) (y x : Fin d → ℚ) (μ : Fin k → ℚ)
    (hQ : ∀ i, 0 ≤ Q i) (hμ : ∀ r, 0 ≤ μ r)
    (hstation : ∀ i, Q i * y i + c i =
      ∑ r : Fin k, μ r * A r i)
    (hactive : ∀ r, ∑ i : Fin d, A r i * y i = b r)
    (hfeasible : ∀ r, b r ≤ ∑ i : Fin d, A r i * x i) :
    diagonalQuadraticObjective Q c y ≤
      diagonalQuadraticObjective Q c x := by
  have hcoord (i : Fin d) :
      (Q i * y i + c i) * (x i - y i) ≤
        (Q i * (x i)^2 / 2 + c i * x i) -
          (Q i * (y i)^2 / 2 + c i * y i) := by
    have hsq : 0 ≤ Q i * (x i - y i)^2 :=
      mul_nonneg (hQ i) (sq_nonneg _)
    nlinarith
  have hsum := Finset.sum_le_sum
    (fun i (_ : i ∈ Finset.univ) => hcoord i)
  have hstationSum :
      (∑ i : Fin d, (Q i * y i + c i) * (x i - y i)) =
      ∑ r : Fin k, μ r *
        ((∑ i : Fin d, A r i * x i) -
          (∑ i : Fin d, A r i * y i)) := by
    calc
      (∑ i : Fin d, (Q i * y i + c i) * (x i - y i)) =
          ∑ i : Fin d, ∑ r : Fin k,
            (μ r * A r i) * (x i - y i) := by
            congr 1
            ext i
            rw [hstation i, Finset.sum_mul]
      _ = ∑ r : Fin k, ∑ i : Fin d,
            (μ r * A r i) * (x i - y i) := Finset.sum_comm
      _ = ∑ r : Fin k, μ r *
            ((∑ i : Fin d, A r i * x i) -
              (∑ i : Fin d, A r i * y i)) := by
            congr 1
            ext r
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            congr 1
            ext i
            ring
  have hnonneg :
      0 ≤ ∑ r : Fin k, μ r *
        ((∑ i : Fin d, A r i * x i) -
          (∑ i : Fin d, A r i * y i)) := by
    apply Finset.sum_nonneg
    intro r _
    rw [hactive r]
    exact mul_nonneg (hμ r) (sub_nonneg.mpr (hfeasible r))
  unfold diagonalQuadraticObjective
  rw [Finset.sum_sub_distrib] at hsum
  rw [hstationSum] at hsum
  linarith

/-- Equal minima of a diagonal convex quadratic agree in every strictly
quadratic coordinate, provided their midpoint is feasible. This is the
uniqueness argument for the selected prices and row potentials; the
unregularized `u` coordinates may differ. -/
theorem diagonalQuadratic_unique_positive_coordinate {d : ℕ}
    (Q c x y : Fin d → ℚ)
    (hQ : ∀ j, 0 ≤ Q j)
    (heq : diagonalQuadraticObjective Q c x =
      diagonalQuadraticObjective Q c y)
    (hmid : diagonalQuadraticObjective Q c x ≤
      diagonalQuadraticObjective Q c (fun j => (x j + y j) / 2))
    (i : Fin d) (hQi : 0 < Q i) : x i = y i := by
  let mid : Fin d → ℚ := fun j => (x j + y j) / 2
  have hmidIdentity :
      2 * diagonalQuadraticObjective Q c mid =
        diagonalQuadraticObjective Q c x +
          diagonalQuadraticObjective Q c y -
          ∑ j : Fin d, Q j * (x j - y j)^2 / 4 := by
    unfold diagonalQuadraticObjective
    rw [Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    ext j
    dsimp [mid]
    ring
  have hsumNonneg (j : Fin d) :
      0 ≤ Q j * (x j - y j)^2 / 4 := by
    exact div_nonneg (mul_nonneg (hQ j) (sq_nonneg _)) (by norm_num)
  have hsumZero :
      (∑ j : Fin d, Q j * (x j - y j)^2 / 4) = 0 := by
    have hnonneg := Finset.sum_nonneg
      (fun j (_ : j ∈ Finset.univ) => hsumNonneg j)
    dsimp [mid] at hmidIdentity
    linarith
  have hsingle : Q i * (x i - y i)^2 / 4 ≤ 0 := by
    have hbound := Finset.single_le_sum
      (fun j (_hj : j ∈ (Finset.univ : Finset (Fin d))) => hsumNonneg j)
      (Finset.mem_univ i)
    rw [hsumZero] at hbound
    exact hbound
  have hprod : Q i * (x i - y i)^2 = 0 := by
    nlinarith [hsumNonneg i]
  have hsq : (x i - y i)^2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hQi)
  nlinarith [sq_nonneg (x i - y i)]

end FairDivision.FE
