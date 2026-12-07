import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTConcreteQueryHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTScaledIntegerHeight
import Mathlib.Tactic

/-!
# Concrete FE query bound for the denominator-cleared KKT matrix

The concrete FE input-height theorem bounds every rational augmented entry
by `4 * H^6`. A rational's numerical magnitude is at most its height, so
the generic denominator-clearing theorem gives one polynomial bit bound for
every integerized entry, uniformly over the active pattern.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

/-- A rational's numerical magnitude is bounded by its numerator height. -/
theorem spernerQPKKT_abs_le_height (q : ℚ) (H : ℕ)
    (hq : Height q H) : |q| ≤ (H : ℚ) := by
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hden1 : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hnum : (q.num.natAbs : ℚ) = |(q.num : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hqnum : |q| ≤ (q.num.natAbs : ℚ) := by
    conv_lhs => rw [← q.num_div_den]
    rw [abs_div, abs_of_nonneg (le_of_lt hden), ← hnum]
    apply (div_le_iff₀ hden).mpr
    simpa using mul_le_mul_of_nonneg_left hden1
      (Nat.cast_nonneg q.num.natAbs)
  exact hqnum.trans (by exact_mod_cast hq.1)

/-- A common input height bounds the numerical magnitude of every
augmented FE KKT entry, regardless of the active rows. -/
theorem spernerQPKKTAugmented_concrete_abs_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (H : ℕ) (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H)
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : Option (FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)) :
    |spernerQPKKTAugmented v rho M₀ lam w active row col| ≤
      ((4 * H ^ 6 : ℕ) : ℚ) := by
  exact spernerQPKKT_abs_le_height _ _
    (spernerQPKKTAugmented_concrete_height
      v rho M₀ lam w active H hn hm hv hrho hM₀ hlam hw row col)

/-- Before taking bit lengths, each integerized KKT entry is at most the
common denominator times the concrete input-height polynomial. -/
theorem spernerQPKKTNum_natAbs_le_concrete {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (H : ℕ) (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H)
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : Option (FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)) :
    (spernerQPKKTNum v rho M₀ lam w active row col).natAbs ≤
      spernerQPKKTDen v rho M₀ lam w active * (4 * H ^ 6) := by
  exact spernerQPKKTNum_natAbs_le_of_entry_abs
    v rho M₀ lam w active (4 * H ^ 6)
    (fun r c => spernerQPKKTAugmented_concrete_abs_le
      v rho M₀ lam w active H hn hm hv hrho hM₀ hlam hw r c)
    row col

/-- Every denominator-cleared KKT entry has bit length polynomial in the
finite augmented-entry count and the common input bit height. -/
theorem natSize_spernerQPKKTNum_le_concrete {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (H : ℕ) (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H)
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : Option (FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)) :
    Nat.size (spernerQPKKTNum v rho M₀ lam w active row col).natAbs ≤
      1 + (Fintype.card
        ((FiniteKKTRow (SpernerQPVar n m)
          (SpernerQPRow n m) active) ×
         Option (FiniteKKTColumn (SpernerQPVar n m)
           (SpernerQPRow n m) active)) + 1) *
        (4 + 6 * Nat.size H) := by
  have hsize : Nat.size (4 * H ^ 6) ≤ 4 + 6 * Nat.size H := by
    have hmul := size_mul_le 4 (H ^ 6)
    have hpow := size_pow_le H 6
    have hfour : Nat.size 4 = 3 := by decide
    omega
  have hnum := natSize_spernerQPKKTNum_le_of_uniform_height
    v rho M₀ lam w active (4 * H ^ 6)
    (fun r c => spernerQPKKTAugmented_concrete_height
      v rho M₀ lam w active H hn hm hv hrho hM₀ hlam hw r c)
    (fun r c => spernerQPKKTAugmented_concrete_abs_le
      v rho M₀ lam w active H hn hm hv hrho hM₀ hlam hw r c)
    row col
  have hmul := Nat.mul_le_mul_left
    (Fintype.card
      ((FiniteKKTRow (SpernerQPVar n m)
        (SpernerQPRow n m) active) ×
       Option (FiniteKKTColumn (SpernerQPVar n m)
         (SpernerQPRow n m) active)) + 1) hsize
  omega

end FairDivision.FE
