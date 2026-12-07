import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTSound
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPRealLift
import FairDivision.Computation.Optimization.Prices.RegularizedDualUnique

/-!
# Rational KKT data identify the real FE selected dual

The same exact rational active-set certificate satisfies KKT over the reals.
Every real boxed-dual competitor acquires `u=(ξ)₊` and is feasible for the
cast matrix. Finite diagonal KKT sufficiency therefore shows that the cast
rational solution minimizes the manuscript's real regularized dual. The
strictly positive quadratic coefficient then permits use of the compiled
real selected-dual uniqueness theorem. This is exact mathematical
correctness; KKT generation and bit-time remain open.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A concrete rational KKT certificate proves global optimality against
all real boxed-dual competitors, not merely rational competitors. -/
theorem SpernerRationalQPKKT.optimal_real {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y) :
    ∀ z ∈ dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ),
      regularizedDualObjective (lam : ℝ)
          ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) ≤
        regularizedDualObjective (lam : ℝ) z := by
  have hoptRat := SpernerRationalQPKKT.optimal_rational
    v rho M₀ lam w y (le_of_lt hlam) cert
  have hu (i : Fin n) : y.positiveXi i = max (y.xi i) 0 :=
    spernerRationalQPOptimum_positivePart v
      (spernerRationalWeight n rho w) M₀ lam hM₀ y hoptRat i
  intro z hz
  have hQ : ∀ col : SpernerQPVar n m,
      (0 : ℝ) ≤ (spernerQPQuadratic lam col : ℝ) := by
    intro col
    have hrealLam : (0 : ℝ) ≤ lam := by
      exact_mod_cast (le_of_lt hlam)
    cases col <;> simp [spernerQPQuadratic] <;> linarith
  have hmu : ∀ r : cert.active,
      (0 : ℝ) ≤ (cert.multiplier r.1 : ℝ) := by
    intro r
    exact_mod_cast cert.multiplier_nonneg r.1 r.2
  have hstation : ∀ col : SpernerQPVar n m,
      (spernerQPQuadratic lam col : ℝ) *
          (spernerQPVarValue y col : ℝ) +
        (spernerQPLinear col : ℝ) =
      ∑ r : cert.active,
        (cert.multiplier r.1 : ℝ) *
          (spernerQPRowCoefficient r.1 col : ℝ) := by
    intro col
    have hcast :
        (spernerQPQuadratic lam col : ℝ) *
            (spernerQPVarValue y col : ℝ) +
          (spernerQPLinear col : ℝ) =
        ∑ row ∈ cert.active,
          (cert.multiplier row : ℝ) *
            (spernerQPRowCoefficient row col : ℝ) := by
      exact_mod_cast cert.stationary col
    exact hcast.trans
      (Finset.sum_coe_sort cert.active
        (fun row => (cert.multiplier row : ℝ) *
          (spernerQPRowCoefficient row col : ℝ))).symm
  have hactive : ∀ r : cert.active,
      (∑ col : SpernerQPVar n m,
        (spernerQPRowCoefficient r.1 col : ℝ) *
          (spernerQPVarValue y col : ℝ)) =
      ((spernerQPRhs v rho M₀ r.1).eval w : ℝ) := by
    intro r
    have hrat :
        (∑ col : SpernerQPVar n m,
          spernerQPRowCoefficient r.1 col *
            spernerQPVarValue y col) =
        (spernerQPRhs v rho M₀ r.1).eval w := by
      rw [← spernerQPRowValue_eq_matrix]
      exact cert.tight r.1 r.2
    exact_mod_cast hrat
  have hzRows := spernerQPRealCandidate_feasible
    v rho M₀ w hM₀ z hz
  have hfeasible : ∀ r : cert.active,
      ((spernerQPRhs v rho M₀ r.1).eval w : ℝ) ≤
      ∑ col : SpernerQPVar n m,
        (spernerQPRowCoefficient r.1 col : ℝ) *
          spernerQPRealCandidate z col := by
    intro r
    rw [← spernerQPRealRowValue_eq_matrix]
    exact hzRows r.1
  have hmin := finiteDiagonalQuadratic_kkt_sufficient
    (fun col : SpernerQPVar n m =>
      (spernerQPQuadratic lam col : ℝ))
    (fun col : SpernerQPVar n m => (spernerQPLinear col : ℝ))
    (fun r : cert.active => fun col =>
      (spernerQPRowCoefficient r.1 col : ℝ))
    (fun r : cert.active =>
      ((spernerQPRhs v rho M₀ r.1).eval w : ℝ))
    (fun col : SpernerQPVar n m =>
      (spernerQPVarValue y col : ℝ))
    (spernerQPRealCandidate z)
    (fun r : cert.active => (cert.multiplier r.1 : ℝ))
    hQ hmu hstation hactive hfeasible
  have hleft :
      finiteDiagonalQuadraticObjective
        (fun col : SpernerQPVar n m =>
          (spernerQPQuadratic lam col : ℝ))
        (fun col : SpernerQPVar n m =>
          (spernerQPLinear col : ℝ))
        (fun col : SpernerQPVar n m =>
          (spernerQPVarValue y col : ℝ)) =
      regularizedDualObjective (lam : ℝ)
        ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) := by
    have hcast :
        finiteDiagonalQuadraticObjective
          (fun col : SpernerQPVar n m =>
            (spernerQPQuadratic lam col : ℝ))
          (fun col : SpernerQPVar n m =>
            (spernerQPLinear col : ℝ))
          (fun col : SpernerQPVar n m =>
            (spernerQPVarValue y col : ℝ)) =
        (spernerQPMatrixObjective lam y : ℝ) := by
      simp [finiteDiagonalQuadraticObjective,
        spernerQPMatrixObjective]
    rw [hcast, spernerQPMatrixObjective_eq]
    exact spernerRationalQPObjective_cast lam y hu
  have hright :
      finiteDiagonalQuadraticObjective
        (fun col : SpernerQPVar n m =>
          (spernerQPQuadratic lam col : ℝ))
        (fun col : SpernerQPVar n m =>
          (spernerQPLinear col : ℝ))
        (spernerQPRealCandidate z) =
      regularizedDualObjective (lam : ℝ) z := by
    exact spernerQPRealMatrixObjective_eq lam z
  simpa only [hleft, hright] using hmin


/-- The rational KKT output is exactly the selected real regularized dual,
whenever that selected dual is supplied by the compiled existence theorem. -/
theorem SpernerRationalQPKKT.eq_selected_real {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (selected : DualPoint n m)
    (hselected : selected ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ))
    (hselectedOptimal : ∀ z ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ),
      regularizedDualObjective (lam : ℝ) selected ≤
        regularizedDualObjective (lam : ℝ) z) :
    ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) =
      selected := by
  let castPoint : DualPoint n m :=
    ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ))
  have hoptRat := SpernerRationalQPKKT.optimal_rational
    v rho M₀ lam w y (le_of_lt hlam) cert
  have hcastFeasible : castPoint ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ) :=
    spernerRationalQPFeasible_realDual v
      (spernerRationalWeight n rho w) M₀ y hoptRat.1
  have hcastOptimal := SpernerRationalQPKKT.optimal_real
    v rho M₀ lam w y hM₀ hlam cert
  have hlamReal : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hsub := regularizedDual_argmax_subsingleton
    (fun i g => (v i g : ℝ))
    (fun i => (spernerRationalWeight n rho w i : ℝ))
    (M₀ : ℝ) (lam : ℝ) hlamReal
  have hargCast : castPoint ∈ Econlib.Optimization.argmax
      (fun z : DualPoint n m => -regularizedDualObjective (lam : ℝ) z)
      (dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ)) := by
    refine ⟨hcastFeasible, ?_⟩
    intro z hz
    exact neg_le_neg (hcastOptimal z hz)
  have hargSelected : selected ∈ Econlib.Optimization.argmax
      (fun z : DualPoint n m => -regularizedDualObjective (lam : ℝ) z)
      (dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ)) := by
    refine ⟨hselected, ?_⟩
    intro z hz
    exact neg_le_neg (hselectedOptimal z hz)
  exact hsub hargCast hargSelected

end FairDivision.FE
