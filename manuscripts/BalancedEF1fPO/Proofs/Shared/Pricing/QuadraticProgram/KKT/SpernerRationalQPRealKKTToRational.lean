import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTRealRational

/-!
# Rationalize a real certificate for the concrete FE selected-price QP

This adapter specializes the generic finite active-row KKT rationality
theorem to the manuscript's fixed `SpernerQPRow`/`SpernerQPVar` system.
It constructs the existing `SpernerRationalQPKKT` structure, retaining
the same active set. The real KKT certificate is an explicit premise;
deriving it from a real optimum is handled by the separate normal-cone
chain. No polynomial-time claim is made here.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A real KKT point of the literal rational FE program yields a rational
QP point with a concrete active-set certificate. -/
theorem spernerRationalQPKKT_of_realKKT {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (yReal : SpernerQPVar n m → ℝ)
    (μReal : active → ℝ)
    (hfeasible : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
        ∑ col : SpernerQPVar n m,
          (spernerQPRowCoefficient row col : ℝ) * yReal col)
    (hmultiplier : ∀ a : active, 0 ≤ μReal a)
    (hstation : ∀ col : SpernerQPVar n m,
      (spernerQPQuadratic lam col : ℝ) * yReal col +
        (spernerQPLinear col : ℝ) =
          ∑ a : active,
            (spernerQPRowCoefficient a.1 col : ℝ) * μReal a)
    (htight : ∀ a : active,
      (∑ col : SpernerQPVar n m,
        (spernerQPRowCoefficient a.1 col : ℝ) * yReal col) =
          ((spernerQPRhs v rho M₀ a.1).eval w : ℝ)) :
    Nonempty (Σ y : SpernerRationalQPPoint n m,
      SpernerRationalQPKKT v rho M₀ lam w y) := by
  classical
  obtain ⟨yRat, μRat, hprimal, hmu, hstat, htightRat⟩ :=
    finiteKKT_rational_of_real
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      active yReal μReal hfeasible hmultiplier hstation htight
  let y : SpernerRationalQPPoint n m :=
    ⟨(fun i => yRat (.xi i)),
      (fun g => yRat (.price g)),
      (fun i => yRat (.positiveXi i))⟩
  have hvalue (col : SpernerQPVar n m) :
      spernerQPVarValue y col = yRat col := by
    cases col <;> rfl
  let multiplier : SpernerQPRow n m → ℚ :=
    fun row => if h : row ∈ active then μRat ⟨row, h⟩ else 0
  refine ⟨⟨y, {
    active := active
    multiplier := multiplier
    feasible := ?_
    multiplier_nonneg := ?_
    tight := ?_
    stationary := ?_
  }⟩⟩
  · intro row
    rw [spernerQPRowValue_eq_matrix]
    simpa only [hvalue] using hprimal row
  · intro row hrow
    change 0 ≤ multiplier row
    simp only [multiplier, dif_pos hrow]
    exact hmu ⟨row, hrow⟩
  · intro row hrow
    rw [spernerQPRowValue_eq_matrix]
    simpa only [hvalue] using htightRat ⟨row, hrow⟩
  · intro col
    rw [hvalue]
    calc
      _ = ∑ a : active,
          spernerQPRowCoefficient a.1 col * μRat a := hstat col
      _ = ∑ a : active,
          multiplier a.1 * spernerQPRowCoefficient a.1 col := by
            apply Finset.sum_congr rfl
            intro a _
            have hm : multiplier a.1 = μRat a := by
              simp [multiplier, a.2]
            rw [hm, mul_comm]
      _ = ∑ row ∈ active,
          multiplier row * spernerQPRowCoefficient row col :=
            Finset.sum_coe_sort active
              (fun row => multiplier row * spernerQPRowCoefficient row col)

end FairDivision.FE
