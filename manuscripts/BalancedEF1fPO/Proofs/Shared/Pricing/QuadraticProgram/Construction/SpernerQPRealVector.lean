import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPRealLift
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerFiniteDiagonalKKT

/-!
# Arbitrary real points of the linearized FE selected-price QP

The selected dual gives a feasible real QP point by setting `u=(ξ)₊`.
The converse needed for optimality is encoded here: any feasible real
matrix vector has a boxed feasible `(ξ,p)` projection, and its `u`
coordinates dominate the positive parts of `ξ`. This makes the existing
real selected-dual minimizer an optimum of the literal linearized QP.

-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Project a real linearized QP vector to its price-potential pair. -/
def spernerQPRealVectorDual {n m : ℕ}
    (x : SpernerQPVar n m → ℝ) : DualPoint n m :=
  ((fun i => x (.xi i)), fun g => x (.price g))

/-- The literal value of one row at an arbitrary real QP vector. -/
def spernerQPRealVectorRowValue {n m : ℕ}
    (row : SpernerQPRow n m) (x : SpernerQPVar n m → ℝ) : ℝ :=
  match row with
  | .dual i g => x (.xi i) + x (.price g)
  | .xiLower i => x (.xi i)
  | .xiUpper i => -x (.xi i)
  | .priceLower g => x (.price g)
  | .priceUpper g => -x (.price g)
  | .positiveLower i => x (.positiveXi i)
  | .positiveUpper i => -x (.positiveXi i)
  | .positiveAboveXi i => x (.positiveXi i) - x (.xi i)

/-- The displayed real row values are exactly the cast rational matrix. -/
theorem spernerQPRealVectorRowValue_eq_matrix {n m : ℕ}
    (row : SpernerQPRow n m) (x : SpernerQPVar n m → ℝ) :
    spernerQPRealVectorRowValue row x =
      ∑ col : SpernerQPVar n m,
        (spernerQPRowCoefficient row col : ℝ) * x col := by
  cases row <;>
    simp [spernerQPRealVectorRowValue, spernerQPVar_sum,
      spernerQPRowCoefficient, apply_ite, mul_ite] <;> ring

/-- Every feasible arbitrary real vector projects to a boxed dual point.
The nonnegative `u` and `u≥ξ` conditions yield `u≥max(ξ,0)`. -/
theorem spernerQPRealVector_feasible_projection {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerQPVar n m → ℝ)
    (hx : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
        ∑ col : SpernerQPVar n m,
          (spernerQPRowCoefficient row col : ℝ) * x col) :
    spernerQPRealVectorDual x ∈
      dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ) ∧
      ∀ i : Fin n,
        max (x (.xi i)) 0 ≤ x (.positiveXi i) := by
  have hrow (row : SpernerQPRow n m) :
      ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
        spernerQPRealVectorRowValue row x := by
    rw [spernerQPRealVectorRowValue_eq_matrix]
    exact hx row
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      have hlo := hrow (.xiLower i)
      have hhi := hrow (.xiUpper i)
      simp [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRealVectorRowValue] at hlo hhi
      simpa [spernerQPRealVectorDual] using
        (abs_le.mpr ⟨hlo, hhi⟩)
    · intro g
      have hlo := hrow (.priceLower g)
      have hhi := hrow (.priceUpper g)
      simp [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRealVectorRowValue] at hlo hhi
      simpa [spernerQPRealVectorDual] using
        (abs_le.mpr ⟨hlo, hhi⟩)
    · intro i g
      have h := hrow (.dual i g)
      simpa [spernerQPRhs_dual_eval,
        spernerQPRealVectorRowValue,
        spernerQPRealVectorDual] using h
  · intro i
    have hzero := hrow (.positiveLower i)
    have habove := hrow (.positiveAboveXi i)
    simp [spernerQPRhs, RationalAffine.eval_const,
      spernerQPRealVectorRowValue] at hzero habove
    exact max_le (by linarith) hzero


/-- The literal real QP objective is the selected-dual objective plus
the surplus in the auxiliary positive-part coordinates. -/
theorem spernerQPRealVector_objective_eq {n m : ℕ}
    (lam : ℚ) (x : SpernerQPVar n m → ℝ) :
    finiteDiagonalQuadraticObjective
        (fun col : SpernerQPVar n m =>
          (spernerQPQuadratic lam col : ℝ))
        (fun col : SpernerQPVar n m =>
          (spernerQPLinear col : ℝ)) x =
      regularizedDualObjective (lam : ℝ)
        (spernerQPRealVectorDual x) +
        ∑ i : Fin n, (x (.positiveXi i) - max (x (.xi i)) 0) := by
  have hxi : (∑ i : Fin n, (lam : ℝ) * x (.xi i) ^ 2) =
      (lam : ℝ) * ∑ i : Fin n, x (.xi i) ^ 2 := by
    exact (Finset.mul_sum Finset.univ
      (fun i : Fin n => x (.xi i) ^ 2) (lam : ℝ)).symm
  have hprice : (∑ g : Fin m, (lam : ℝ) * x (.price g) ^ 2) =
      (lam : ℝ) * ∑ g : Fin m, x (.price g) ^ 2 := by
    exact (Finset.mul_sum Finset.univ
      (fun g : Fin m => x (.price g) ^ 2) (lam : ℝ)).symm
  simp [finiteDiagonalQuadraticObjective, spernerQPVar_sum,
    spernerQPQuadratic, spernerQPLinear,
    spernerQPRealVectorDual, regularizedDualObjective,
    balancedDualObjective, dualQuadraticPenalty,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [show ∀ a : ℝ, 2 * (lam : ℝ) * a ^ 2 / 2 =
    (lam : ℝ) * a ^ 2 by intro a; ring]
  rw [hxi, hprice]
  ring

/-- A selected minimizer of the real boxed dual gives a minimizer of
the literal real linearized quadratic program by taking `u=(ξ)₊`. -/
theorem spernerQPRealCandidate_optimal {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (selected : DualPoint n m)
    (hselected : selected ∈
      dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ))
    (hoptimal : ∀ z ∈
      dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ),
      regularizedDualObjective (lam : ℝ) selected ≤
        regularizedDualObjective (lam : ℝ) z)
    (hM₀ : 0 ≤ M₀) :
    ∀ x : SpernerQPVar n m → ℝ,
      (∀ row : SpernerQPRow n m,
        ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
          ∑ col : SpernerQPVar n m,
            (spernerQPRowCoefficient row col : ℝ) * x col) →
      finiteDiagonalQuadraticObjective
        (fun col : SpernerQPVar n m =>
          (spernerQPQuadratic lam col : ℝ))
        (fun col : SpernerQPVar n m =>
          (spernerQPLinear col : ℝ))
        (spernerQPRealCandidate selected) ≤
      finiteDiagonalQuadraticObjective
        (fun col : SpernerQPVar n m =>
          (spernerQPQuadratic lam col : ℝ))
        (fun col : SpernerQPVar n m =>
          (spernerQPLinear col : ℝ)) x := by
  intro x hx
  have hproj :=
    spernerQPRealVector_feasible_projection v rho M₀ w x hx
  have hsurplus :
      0 ≤ ∑ i : Fin n,
        (x (.positiveXi i) - max (x (.xi i)) 0) := by
    apply Finset.sum_nonneg
    intro i _
    exact sub_nonneg.mpr (hproj.2 i)
  have hxObjective := spernerQPRealVector_objective_eq lam x
  have hselectedObjective :=
    spernerQPRealVector_objective_eq lam
      (spernerQPRealCandidate selected)
  have hselectedProjection :
      spernerQPRealVectorDual
        (spernerQPRealCandidate selected) = selected := by
    cases selected with
    | mk ξ p => rfl
  have hselectedSurplus :
      (∑ i : Fin n,
        (spernerQPRealCandidate selected (.positiveXi i) -
          max (spernerQPRealCandidate selected (.xi i)) 0)) = 0 := by
    simp [spernerQPRealCandidate]
  rw [hselectedProjection, hselectedSurplus, add_zero] at hselectedObjective
  have hmin := hoptimal (spernerQPRealVectorDual x) hproj.1
  linarith


/-- The real boxed dual has a selected minimizer whenever the box is
nonempty. The FE midpoint lemma supplies nonemptiness at `M₀=4V+1`. -/
theorem exists_spernerRealBoxedDualMinimizer {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ)
    (hnonempty :
      (dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ))
        (M₀ : ℝ)).Nonempty) :
    ∃ selected : DualPoint n m,
      selected ∈ dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ))
        (M₀ : ℝ) ∧
      ∀ z ∈ dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ))
        (M₀ : ℝ),
        regularizedDualObjective (lam : ℝ) selected ≤
          regularizedDualObjective (lam : ℝ) z := by
  have hcompact := dualFeasibleBox_isCompact
    (fun i g => (v i g : ℝ))
    (fun i => (spernerRationalWeight n rho w i : ℝ))
    (M₀ : ℝ)
  obtain ⟨selected, hs, hmin⟩ :=
    hcompact.exists_isMinOn hnonempty
      (regularizedDualObjective_continuous (lam : ℝ)).continuousOn
  exact ⟨selected, hs, fun z hz => hmin hz⟩

end FairDivision.FE
