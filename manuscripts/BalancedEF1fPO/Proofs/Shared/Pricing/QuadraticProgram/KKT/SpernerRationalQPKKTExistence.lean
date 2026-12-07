import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRealVector
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTRealExistence
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPRealKKTToRational

/-!
# Mathematical existence of an exact rational FE QP KKT certificate

A compact real boxed dual has a minimizer. Adjoining the positive-part
coordinates gives a minimizer of the manuscript's literal linearized QP.
Finite active-row KKT necessity produces real multipliers. The complete
KKT system has rational coefficients, so the compiled rational-real
feasibility transfer yields a rational primal/multiplier certificate.
This proof establishes mathematical existence only; it does not establish
a polynomial-time QP solver or polynomial output-bit bound.

-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The literal FE rational QP admits an exact rational KKT certificate
when its boxed dual is nonempty and its quadratic penalty is nonnegative. -/
theorem exists_spernerRationalQPKKT_of_box_nonempty {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ)
    (hM₀ : 0 ≤ M₀) (hlam : 0 ≤ lam)
    (hnonempty :
      (dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ))
        (M₀ : ℝ)).Nonempty) :
    Nonempty (Σ y : SpernerRationalQPPoint n m,
      SpernerRationalQPKKT v rho M₀ lam w y) := by
  classical
  obtain ⟨selected, hselected, hselectedOptimal⟩ :=
    exists_spernerRealBoxedDualMinimizer
      v rho M₀ lam w hnonempty
  let yReal : SpernerQPVar n m → ℝ :=
    spernerQPRealCandidate selected
  have hfeasible : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
        ∑ col : SpernerQPVar n m,
          (spernerQPRowCoefficient row col : ℝ) * yReal col := by
    intro row
    rw [← spernerQPRealRowValue_eq_matrix]
    exact spernerQPRealCandidate_feasible
      v rho M₀ w hM₀ selected hselected row
  have hQ : ∀ col : SpernerQPVar n m,
      0 ≤ (spernerQPQuadratic lam col : ℝ) := by
    intro col
    have hlamReal : (0 : ℝ) ≤ lam := by exact_mod_cast hlam
    cases col <;> simp [spernerQPQuadratic] <;> linarith
  have hoptimal : ∀ x : SpernerQPVar n m → ℝ,
      (∀ row : SpernerQPRow n m,
        ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
          ∑ col : SpernerQPVar n m,
            (spernerQPRowCoefficient row col : ℝ) * x col) →
      finiteDiagonalQuadraticObjective
        (fun col : SpernerQPVar n m =>
          (spernerQPQuadratic lam col : ℝ))
        (fun col : SpernerQPVar n m =>
          (spernerQPLinear col : ℝ)) yReal ≤
      finiteDiagonalQuadraticObjective
        (fun col : SpernerQPVar n m =>
          (spernerQPQuadratic lam col : ℝ))
        (fun col : SpernerQPVar n m =>
          (spernerQPLinear col : ℝ)) x :=
    spernerQPRealCandidate_optimal
      v rho M₀ lam w selected hselected hselectedOptimal hM₀
  obtain ⟨active, μReal, hactive, hμReal, hstationReal⟩ :=
    finite_diagonal_kkt_of_real_optimum
      (fun col : SpernerQPVar n m =>
        (spernerQPQuadratic lam col : ℝ))
      (fun col : SpernerQPVar n m =>
        (spernerQPLinear col : ℝ))
      yReal
      (fun row col =>
        (spernerQPRowCoefficient row col : ℝ))
      (fun row => ((spernerQPRhs v rho M₀ row).eval w : ℝ))
      hQ hfeasible hoptimal
  have hstation : ∀ col : SpernerQPVar n m,
      (spernerQPQuadratic lam col : ℝ) * yReal col +
        (spernerQPLinear col : ℝ) =
          ∑ a : active,
            (spernerQPRowCoefficient a.1 col : ℝ) * μReal a := by
    intro col
    simpa [finiteDiagonalGradient, mul_comm] using hstationReal col
  have htight : ∀ a : active,
      (∑ col : SpernerQPVar n m,
        (spernerQPRowCoefficient a.1 col : ℝ) * yReal col) =
          ((spernerQPRhs v rho M₀ a.1).eval w : ℝ) := by
    intro a
    exact (hactive a.1).mp a.2
  exact spernerRationalQPKKT_of_realKKT
    v rho M₀ lam w active yReal μReal
    hfeasible hμReal hstation htight

/-- At the manuscript's radius `M₀=4V+1`, the rational midpoint supplies
nonemptiness and hence an exact rational KKT certificate. -/
theorem exists_spernerRationalQPKKT_at_manuscript_radius {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho lam : ℚ)
    (w : Fin n → ℚ) (V : ℚ)
    (hV : 0 ≤ V) (hlam : 0 ≤ lam)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V) :
    Nonempty (Σ y : SpernerRationalQPPoint n m,
      SpernerRationalQPKKT v rho (4 * V + 1) lam w y) := by
  have hmid := spernerQPInteriorPoint_feasible
    v (spernerRationalWeight n rho w) V hV hweighted
  have hnonempty :
      (dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ))
        ((4 * V + 1 : ℚ) : ℝ)).Nonempty :=
    ⟨((fun i => ((spernerQPInteriorPoint n m (4 * V + 1)).xi i : ℝ)),
      fun g => ((spernerQPInteriorPoint n m (4 * V + 1)).price g : ℝ)),
      spernerRationalQPFeasible_realDual
        v (spernerRationalWeight n rho w) (4 * V + 1)
        (spernerQPInteriorPoint n m (4 * V + 1)) hmid⟩
  have hM : (0 : ℚ) ≤ 4 * V + 1 := by linarith
  exact exists_spernerRationalQPKKT_of_box_nonempty
    v rho (4 * V + 1) lam w hM hlam hnonempty

end FairDivision.FE
