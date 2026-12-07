import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerPaddedKKTLinearSystem

/-!
# Decode fixed-size masked weak rows to the literal FE KKT certificate

The generic padded weak inequalities use the manuscript's literal FE
quadratic, linear, and row coefficients. Every weak-system point gives a
full-row KKT witness and hence the existing active-set certificate.
Conversely, every full-row witness satisfies those exact weak rows.

This file compiles and its focused audit reports only standard Lean axioms.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.FE

/-- Pack a literal FE QP point and a full-row multiplier vector into
fixed-size tagged coordinates. -/
def spernerQPPaddedPoint {n m : ℕ}
    (y : SpernerRationalQPPoint n m)
    (μ : SpernerQPRow n m → ℚ) :
    PaddedKKTColumn (SpernerQPVar n m) (SpernerQPRow n m) → ℚ
  | .inl col => spernerQPVarValue y col
  | .inr row => μ row

/-- The literal FE QP coordinates read from an arbitrary full-row weak
point, independently of its feasibility proof. -/
def spernerQPPaddedWeakPoint {n m : ℕ}
    (z : PaddedKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) → ℚ) : SpernerRationalQPPoint n m :=
  ⟨(fun i => z (.inl (.xi i))),
    (fun g => z (.inl (.price g))),
    (fun i => z (.inl (.positiveXi i)))⟩

/-- Decode an arbitrary rational solution of the fixed-size weak system
into a padded KKT witness at the explicitly decoded FE point. -/
noncomputable def spernerQPPaddedKKT_of_weak
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (z : PaddedKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) → ℚ)
    (hz : PaddedKKTWeakSystem
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      mask z) :
    SpernerQPPaddedKKT v rho M₀ lam w
      (spernerQPPaddedWeakPoint z) mask := by
  let y : SpernerRationalQPPoint n m := spernerQPPaddedWeakPoint z
  change SpernerQPPaddedKKT v rho M₀ lam w y mask
  have hvalue (col : SpernerQPVar n m) :
      spernerQPVarValue y col = z (.inl col) := by
    cases col <;> rfl
  obtain ⟨hprimal, hmult, hinactive, hstation, htight⟩ :=
    (paddedKKTWeakSystem_iff
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      mask z).mp hz
  refine {
    multiplier := fun row => z (.inr row)
    feasible := ?_
    multiplier_nonneg := hmult
    inactive_zero := hinactive
    tight := ?_
    stationary := ?_
  }
  · intro row
    rw [spernerQPRowValue_eq_matrix]
    simpa only [hvalue] using hprimal row
  · intro row htrue
    rw [spernerQPRowValue_eq_matrix]
    simpa only [hvalue] using htight row htrue
  · intro col
    calc
      spernerQPQuadratic lam col * spernerQPVarValue y col +
          spernerQPLinear col =
        ∑ row : SpernerQPRow n m,
          spernerQPRowCoefficient row col * z (.inr row) := by
            simpa only [hvalue] using hstation col
      _ = ∑ row : SpernerQPRow n m,
          z (.inr row) * spernerQPRowCoefficient row col := by
            apply Finset.sum_congr rfl
            intro row _
            ring

/-- Every literal padded FE KKT witness satisfies the fixed-size weak
matrix system at its packed point. -/
theorem spernerQPPaddedKKT_weak_of_cert
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (mask : SpernerQPRow n m → Bool)
    (padded : SpernerQPPaddedKKT v rho M₀ lam w y mask) :
    PaddedKKTWeakSystem
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      mask (spernerQPPaddedPoint y padded.multiplier) := by
  apply (paddedKKTWeakSystem_iff
    (spernerQPQuadratic lam) spernerQPLinear
    spernerQPRowCoefficient
    (fun row => (spernerQPRhs v rho M₀ row).eval w)
    mask (spernerQPPaddedPoint y padded.multiplier)).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro row
    have h := padded.feasible row
    rw [spernerQPRowValue_eq_matrix] at h
    simpa only [spernerQPPaddedPoint] using h
  · intro row
    exact padded.multiplier_nonneg row
  · intro row hfalse
    exact padded.inactive_zero row hfalse
  · intro col
    calc
      spernerQPQuadratic lam col *
          spernerQPPaddedPoint y padded.multiplier (.inl col) +
          spernerQPLinear col =
        ∑ row : SpernerQPRow n m,
          padded.multiplier row * spernerQPRowCoefficient row col :=
            padded.stationary col
      _ = ∑ row : SpernerQPRow n m,
          spernerQPRowCoefficient row col *
            spernerQPPaddedPoint y padded.multiplier (.inr row) := by
            apply Finset.sum_congr rfl
            intro row _
            simp only [spernerQPPaddedPoint]
            ring
  · intro row htrue
    have h := padded.tight row htrue
    rw [spernerQPRowValue_eq_matrix] at h
    simpa only [spernerQPPaddedPoint] using h

end FairDivision.FE
