import ArithmeticPrograms.WordPrograms.BinarySizeBounds

/-!
# Binary length of the Gram LP coordinate-gap denominator

The Gram route uses `k! (1 + r B²)^k`. Its binary length is polynomial in
`k`, `r`, and the input coefficient bit length. This file records the explicit
bound independently of the LP proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The integer Gram entry bound has polynomial binary length. -/
theorem natSize_gramCoefficient_le (r B : ℕ) :
    Nat.size (r * B ^ 2 + 1) ≤
      2 + Nat.size r + 2 * Nat.size B := by
  calc
    Nat.size (r * B ^ 2 + 1) ≤
        Nat.size (r * B ^ 2) + 1 := natSize_succ_le _
    _ ≤ Nat.size r + Nat.size (B ^ 2) + 1 := by
      have h := natSize_mul_le r (B ^ 2)
      omega
    _ ≤ Nat.size r + (1 + 2 * Nat.size B) + 1 := by
      have h := natSize_pow_le B 2
      omega
    _ = 2 + Nat.size r + 2 * Nat.size B := by omega

/-- Explicit polynomial binary-length bound for the Gram denominator. -/
theorem natSize_gramDenominator_le (k r B : ℕ) :
    Nat.size (k.factorial * (r * B ^ 2 + 1) ^ k) ≤
      2 + k * (k + (2 + Nat.size r + 2 * Nat.size B)) := by
  calc
    Nat.size (k.factorial * (r * B ^ 2 + 1) ^ k) ≤
        2 + k * (k + Nat.size (r * B ^ 2 + 1)) :=
      natSize_factorial_mul_pow_le_polynomial k _
    _ ≤ 2 + k * (k + (2 + Nat.size r + 2 * Nat.size B)) := by
      have h := natSize_gramCoefficient_le r B
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left k (Nat.add_le_add_left h k)) 2

end FairDivision.FE
