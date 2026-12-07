import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTInputBounds
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScalingBits
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# One integer denominator for an FE active-KKT weak system

The active KKT weak rows contain both a coefficient matrix and a right-hand
side. Appending the right-hand side as an `Option.none` column lets us reuse
Mathlib's `Matrix.den`, `Matrix.num`, and `Matrix.num_div_den` to clear every
rational entry by the same positive denominator. The denominator's binary
length is bounded by the total input-entry denominator length using the
already compiled finite-product size lemma.

This is source-staged and outside `FE.Certificate`. It is an exact encoding
and output-length ingredient, not a polynomial-time QP solver.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The literal rational active-KKT weak system, with its RHS appended as
one extra column for uniform integer clearing. -/
def spernerQPKKTAugmented {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m)) :
    Matrix
      (FiniteKKTRow (SpernerQPVar n m) (SpernerQPRow n m) active)
      (Option (FiniteKKTColumn (SpernerQPVar n m)
        (SpernerQPRow n m) active)) ℚ :=
  fun row col => match col with
    | none => finiteKKTRhs spernerQPLinear
        (fun r => (spernerQPRhs v rho M₀ r).eval w) active row
    | some j => finiteKKTMatrix
        (spernerQPQuadratic lam) spernerQPRowCoefficient
        active row j

/-- The common positive denominator of the augmented weak system. -/
def spernerQPKKTDen {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m)) : ℕ :=
  (spernerQPKKTAugmented v rho M₀ lam w active).den

/-- Every augmented rational entry after one common scaling, as an integer. -/
def spernerQPKKTNum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m)) :
    Matrix
      (FiniteKKTRow (SpernerQPVar n m) (SpernerQPRow n m) active)
      (Option (FiniteKKTColumn (SpernerQPVar n m)
        (SpernerQPRow n m) active)) ℤ :=
  (spernerQPKKTAugmented v rho M₀ lam w active).num

theorem spernerQPKKTDen_pos {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m)) :
    0 < spernerQPKKTDen v rho M₀ lam w active := by
  exact Nat.pos_of_ne_zero
    (Matrix.den_ne_zero (spernerQPKKTAugmented v rho M₀ lam w active))

/-- Integerized KKT matrix entries are exactly the common denominator
times their rational originals. -/
theorem spernerQPKKTNum_matrix_eq {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active) :
    (spernerQPKKTNum v rho M₀ lam w active row (some col) : ℚ) =
      (spernerQPKKTDen v rho M₀ lam w active : ℚ) *
        finiteKKTMatrix (spernerQPQuadratic lam)
          spernerQPRowCoefficient active row col := by
  let M := spernerQPKKTAugmented v rho M₀ lam w active
  have hd : (M.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.den_ne_zero
  have hq : (M.num row (some col) : ℚ) =
      (M.den : ℚ) * M row (some col) := by
    have hmul : (M.num row (some col) : ℚ) =
        M row (some col) * (M.den : ℚ) :=
      (div_eq_iff hd).mp (Matrix.num_div_den M row (some col))
    simpa only [mul_comm] using hmul
  simpa [M, spernerQPKKTNum, spernerQPKKTDen,
    spernerQPKKTAugmented] using hq

/-- The appended integer RHS has the same common scaling. -/
theorem spernerQPKKTNum_rhs_eq {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active) :
    (spernerQPKKTNum v rho M₀ lam w active row none : ℚ) =
      (spernerQPKKTDen v rho M₀ lam w active : ℚ) *
        finiteKKTRhs spernerQPLinear
          (fun r => (spernerQPRhs v rho M₀ r).eval w)
          active row := by
  let M := spernerQPKKTAugmented v rho M₀ lam w active
  have hd : (M.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.den_ne_zero
  have hq : (M.num row none : ℚ) =
      (M.den : ℚ) * M row none := by
    have hmul : (M.num row none : ℚ) =
        M row none * (M.den : ℚ) :=
      (div_eq_iff hd).mp (Matrix.num_div_den M row none)
    simpa only [mul_comm] using hmul
  simpa [M, spernerQPKKTNum, spernerQPKKTDen,
    spernerQPKKTAugmented] using hq

/-- The common denominator's bit length is at most the total bit length of
the augmented rational entry denominators, plus one. -/
theorem natSize_spernerQPKKTDen_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m)) :
    let M := spernerQPKKTAugmented v rho M₀ lam w active
    Nat.size (spernerQPKKTDen v rho M₀ lam w active) ≤
      1 + ∑ p :
        (FiniteKKTRow (SpernerQPVar n m) (SpernerQPRow n m) active) ×
          Option (FiniteKKTColumn (SpernerQPVar n m)
            (SpernerQPRow n m) active),
        Nat.size ((M p.1 p.2).den) := by
  dsimp only
  let M := spernerQPKKTAugmented v rho M₀ lam w active
  have hdvd : M.den ∣ ∏ p :
      (FiniteKKTRow (SpernerQPVar n m) (SpernerQPRow n m) active) ×
        Option (FiniteKKTColumn (SpernerQPVar n m)
          (SpernerQPRow n m) active),
      (M p.1 p.2).den := by
    change (Finset.univ.lcm (fun p :
      (FiniteKKTRow (SpernerQPVar n m) (SpernerQPRow n m) active) ×
        Option (FiniteKKTColumn (SpernerQPVar n m)
          (SpernerQPRow n m) active) => (M p.1 p.2).den)) ∣ _
    exact Finset.lcm_dvd_prod _ _
  have hpos : 0 < ∏ p :
      (FiniteKKTRow (SpernerQPVar n m) (SpernerQPRow n m) active) ×
        Option (FiniteKKTColumn (SpernerQPVar n m)
          (SpernerQPRow n m) active),
      (M p.1 p.2).den := by
    apply Finset.prod_pos
    intro p _
    exact (M p.1 p.2).den_pos
  have hle : M.den ≤ ∏ p :
      (FiniteKKTRow (SpernerQPVar n m) (SpernerQPRow n m) active) ×
        Option (FiniteKKTColumn (SpernerQPVar n m)
          (SpernerQPRow n m) active),
      (M p.1 p.2).den := Nat.le_of_dvd hpos hdvd
  calc
    Nat.size M.den ≤
        Nat.size (∏ p :
          (FiniteKKTRow (SpernerQPVar n m)
            (SpernerQPRow n m) active) ×
          Option (FiniteKKTColumn (SpernerQPVar n m)
            (SpernerQPRow n m) active),
          (M p.1 p.2).den) := Nat.size_le_size hle
    _ ≤ 1 + ∑ p :
        (FiniteKKTRow (SpernerQPVar n m)
          (SpernerQPRow n m) active) ×
        Option (FiniteKKTColumn (SpernerQPVar n m)
          (SpernerQPRow n m) active),
        Nat.size ((M p.1 p.2).den) := by
      simpa using natSize_finset_prod_le_one_add_sum
        (Finset.univ : Finset
          ((FiniteKKTRow (SpernerQPVar n m)
            (SpernerQPRow n m) active) ×
           Option (FiniteKKTColumn (SpernerQPVar n m)
             (SpernerQPRow n m) active)))
        (fun p => (M p.1 p.2).den)

end FairDivision.FE
