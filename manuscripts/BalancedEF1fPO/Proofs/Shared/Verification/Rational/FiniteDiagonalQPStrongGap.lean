import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerFiniteDiagonalKKT

/-!
# Finite-index quantitative KKT gap for the selected-price QP

The manuscript's finite-index KKT equations give more than optimality: the gap above an
exact optimum controls the squared displacement in every coordinate with a
positive quadratic coefficient. This is an exact-output recovery ingredient
for an ellipsoid threshold search. A polynomial denominator bound and
reconstruction algorithm remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A feasible competitor's objective gap dominates the positive diagonal
quadratic energy around a KKT optimum. -/
theorem finiteDiagonalQuadratic_kkt_strong_gap {V R : Type*} [Fintype V] [Fintype R]
    (Q c : V → ℚ) (A : R → V → ℚ)
    (b : R → ℚ) (y x : V → ℚ) (μ : R → ℚ)
    (hμ : ∀ r, 0 ≤ μ r)
    (hstation : ∀ i, Q i * y i + c i =
      ∑ r : R, μ r * A r i)
    (hactive : ∀ r, ∑ i : V, A r i * y i = b r)
    (hfeasible : ∀ r, b r ≤ ∑ i : V, A r i * x i) :
    (∑ i : V, Q i * (x i - y i)^2 / 2) ≤
      finiteDiagonalQuadraticObjective Q c x -
        finiteDiagonalQuadraticObjective Q c y := by
  have hcoord (i : V) :
      (Q i * (x i)^2 / 2 + c i * x i) -
          (Q i * (y i)^2 / 2 + c i * y i) =
        (Q i * y i + c i) * (x i - y i) +
          Q i * (x i - y i)^2 / 2 := by ring
  have hsum :
      finiteDiagonalQuadraticObjective Q c x -
          finiteDiagonalQuadraticObjective Q c y =
        (∑ i : V, (Q i * y i + c i) * (x i - y i)) +
          ∑ i : V, Q i * (x i - y i)^2 / 2 := by
    unfold finiteDiagonalQuadraticObjective
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact hcoord i
  have hstationSum :
      (∑ i : V, (Q i * y i + c i) * (x i - y i)) =
      ∑ r : R, μ r *
        ((∑ i : V, A r i * x i) -
          (∑ i : V, A r i * y i)) := by
    calc
      (∑ i : V, (Q i * y i + c i) * (x i - y i)) =
          ∑ i : V, ∑ r : R,
            (μ r * A r i) * (x i - y i) := by
            congr 1
            ext i
            rw [hstation i, Finset.sum_mul]
      _ = ∑ r : R, ∑ i : V,
            (μ r * A r i) * (x i - y i) := Finset.sum_comm
      _ = ∑ r : R, μ r *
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
      0 ≤ ∑ r : R, μ r *
        ((∑ i : V, A r i * x i) -
          (∑ i : V, A r i * y i)) := by
    apply Finset.sum_nonneg
    intro r _
    rw [hactive r]
    exact mul_nonneg (hμ r) (sub_nonneg.mpr (hfeasible r))
  rw [hsum, hstationSum]
  linarith

/-- In any positive quadratic coordinate, the objective gap bounds the
square of that coordinate's displacement. -/
theorem finiteDiagonalQuadratic_kkt_coordinate_gap {V R : Type*} [Fintype V] [Fintype R]
    (Q c : V → ℚ) (A : R → V → ℚ)
    (b : R → ℚ) (y x : V → ℚ) (μ : R → ℚ)
    (hQ : ∀ j, 0 ≤ Q j) (hμ : ∀ r, 0 ≤ μ r)
    (hstation : ∀ j, Q j * y j + c j =
      ∑ r : R, μ r * A r j)
    (hactive : ∀ r, ∑ j : V, A r j * y j = b r)
    (hfeasible : ∀ r, b r ≤ ∑ j : V, A r j * x j)
    (i : V) :
    Q i * (x i - y i)^2 / 2 ≤
      finiteDiagonalQuadraticObjective Q c x -
        finiteDiagonalQuadraticObjective Q c y := by
  have hnonneg (j : V) :
      0 ≤ Q j * (x j - y j)^2 / 2 :=
    div_nonneg (mul_nonneg (hQ j) (sq_nonneg _)) (by norm_num)
  have hsingle :
      Q i * (x i - y i)^2 / 2 ≤
        ∑ j : V, Q j * (x j - y j)^2 / 2 :=
    Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (V))) => hnonneg j)
      (Finset.mem_univ i)
  exact hsingle.trans
    (finiteDiagonalQuadratic_kkt_strong_gap Q c A b y x μ
      hμ hstation hactive hfeasible)

/-- An objective gap below the quadratic energy of a chosen radius forces
the selected coordinate into that exact rational interval. -/
theorem finiteDiagonalQuadratic_kkt_coordinate_close {V R : Type*} [Fintype V] [Fintype R]
    (Q c : V → ℚ) (A : R → V → ℚ)
    (b : R → ℚ) (y x : V → ℚ) (μ : R → ℚ)
    (hQ : ∀ j, 0 ≤ Q j) (hμ : ∀ r, 0 ≤ μ r)
    (hstation : ∀ j, Q j * y j + c j =
      ∑ r : R, μ r * A r j)
    (hactive : ∀ r, ∑ j : V, A r j * y j = b r)
    (hfeasible : ∀ r, b r ≤ ∑ j : V, A r j * x j)
    (i : V) (hQi : 0 < Q i) (η : ℚ) (hη : 0 < η)
    (hsmall : finiteDiagonalQuadraticObjective Q c x -
      finiteDiagonalQuadraticObjective Q c y < Q i * η^2 / 2) :
    |x i - y i| < η := by
  have hcoord := finiteDiagonalQuadratic_kkt_coordinate_gap
    Q c A b y x μ hQ hμ hstation hactive hfeasible i
  have hstrict : Q i * (x i - y i)^2 / 2 <
      Q i * η^2 / 2 := hcoord.trans_lt hsmall
  have hscaled : Q i * (x i - y i)^2 < Q i * η^2 := by
    linarith
  have hsq : (x i - y i)^2 < η^2 :=
    lt_of_mul_lt_mul_left hscaled hQi.le
  nlinarith [sq_abs (x i - y i), abs_nonneg (x i - y i)]

end FairDivision.FE
