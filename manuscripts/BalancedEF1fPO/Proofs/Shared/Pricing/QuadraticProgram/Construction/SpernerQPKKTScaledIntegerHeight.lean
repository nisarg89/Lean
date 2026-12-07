import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTUniformHeight
import Lax109476Proofs.RationalSizeBounds

/-!
# Bit size of the denominator-cleared FE KKT weak system

The augmented integer matrix is the exact augmented rational matrix
multiplied by its positive common denominator. A uniform entry magnitude
bound therefore turns the denominator bit bound into an integer-entry bit
bound. This remains independent of the choice of active rows.
-/

set_option autoImplicit false

open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

namespace FairDivision.FE

/-- Every augmented integer entry is at most the common denominator times
an upper bound on the corresponding rational magnitude. -/
theorem spernerQPKKTNum_natAbs_le_of_entry_abs
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (B : ℕ)
    (habs : ∀ row col,
      |spernerQPKKTAugmented v rho M₀ lam w active row col| ≤ (B : ℚ))
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : Option (FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)) :
    (spernerQPKKTNum v rho M₀ lam w active row col).natAbs ≤
      spernerQPKKTDen v rho M₀ lam w active * B := by
  let M := spernerQPKKTAugmented v rho M₀ lam w active
  have hd : (M.den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr M.den_ne_zero
  have hnum : (M.num row col : ℚ) =
      M row col * (M.den : ℚ) :=
    (div_eq_iff hd).mp (Matrix.num_div_den M row col)
  have hcast : ((M.num row col).natAbs : ℚ) =
      |(M.num row col : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hnonneg : (0 : ℚ) ≤ (M.den : ℚ) := by positivity
  have hbound : ((M.num row col).natAbs : ℚ) ≤
      ((M.den * B : ℕ) : ℚ) := by
    calc
      ((M.num row col).natAbs : ℚ) = |(M.num row col : ℚ)| := hcast
      _ = |M row col| * (M.den : ℚ) := by
        rw [hnum, abs_mul, abs_of_nonneg hnonneg]
      _ ≤ (B : ℚ) * (M.den : ℚ) :=
        mul_le_mul_of_nonneg_right (habs row col) hnonneg
      _ = ((M.den * B : ℕ) : ℚ) := by push_cast; ring
  exact_mod_cast hbound

/-- The scaled integer entries have bit size linear in the augmented matrix
entry count and the common rational input height bit size. -/
theorem natSize_spernerQPKKTNum_le_of_uniform_height
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (B : ℕ)
    (hheight : ∀ row col,
      Height (spernerQPKKTAugmented v rho M₀ lam w active row col) B)
    (habs : ∀ row col,
      |spernerQPKKTAugmented v rho M₀ lam w active row col| ≤ (B : ℚ))
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : Option (FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)) :
    Nat.size (spernerQPKKTNum v rho M₀ lam w active row col).natAbs ≤
      1 + (Fintype.card
        ((FiniteKKTRow (SpernerQPVar n m)
          (SpernerQPRow n m) active) ×
         Option (FiniteKKTColumn (SpernerQPVar n m)
           (SpernerQPRow n m) active)) + 1) * Nat.size B := by
  have hentry := spernerQPKKTNum_natAbs_le_of_entry_abs
    v rho M₀ lam w active B habs row col
  have hden := natSize_spernerQPKKTDen_le_of_uniform_height
    v rho M₀ lam w active B hheight
  let E := Fintype.card
    ((FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active) ×
     Option (FiniteKKTColumn (SpernerQPVar n m)
       (SpernerQPRow n m) active))
  change Nat.size (spernerQPKKTDen v rho M₀ lam w active) ≤
    1 + E * Nat.size B at hden
  change Nat.size (spernerQPKKTNum v rho M₀ lam w active row col).natAbs ≤
    1 + (E + 1) * Nat.size B
  calc
    Nat.size (spernerQPKKTNum v rho M₀ lam w active row col).natAbs ≤
        Nat.size (spernerQPKKTDen v rho M₀ lam w active * B) :=
      Nat.size_le_size hentry
    _ ≤ Nat.size (spernerQPKKTDen v rho M₀ lam w active) +
        Nat.size B :=
      size_mul_le (spernerQPKKTDen v rho M₀ lam w active) B
    _ ≤ (1 + E * Nat.size B) + Nat.size B :=
      Nat.add_le_add_right hden (Nat.size B)
    _ = 1 + (E + 1) * Nat.size B := by ring

end FairDivision.FE
