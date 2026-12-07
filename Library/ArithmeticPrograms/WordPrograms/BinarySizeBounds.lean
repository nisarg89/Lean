import Mathlib

/-!
# Binary length bounds for exact rational linear algebra

Determinant and Cramer bounds in the FE computational proofs contain
`k! * B^k`. The following elementary binary-length inequalities show that
its encoding length is polynomial in matrix size `k` and the bit length of
`B`. They do not assert an algorithmic running-time bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Adding one increases binary length by at most one. -/
theorem natSize_succ_le (a : ℕ) :
    Nat.size (a + 1) ≤ Nat.size a + 1 := by
  have ha : a + 1 ≤ 2 ^ Nat.size a := Nat.succ_le_of_lt (Nat.lt_size_self a)
  apply Nat.size_le.mpr
  calc
    a + 1 ≤ 2 ^ Nat.size a := ha
    _ < 2 ^ (Nat.size a + 1) := by
      rw [pow_succ]
      have hp : 0 < 2 ^ Nat.size a := pow_pos (by norm_num) _
      omega

/-- Binary length is subadditive under multiplication. -/
theorem natSize_mul_le (a b : ℕ) :
    Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  by_cases ha : a = 0
  · simp [ha]
  have hpos : 0 < a := Nat.pos_of_ne_zero ha
  have h : a * b < 2 ^ Nat.size a * 2 ^ Nat.size b := by
    calc
      a * b < a * 2 ^ Nat.size b :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) hpos
      _ ≤ 2 ^ Nat.size a * 2 ^ Nat.size b :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_size_self a))
  apply Nat.size_le.mpr
  simpa [← pow_add] using h

/-- A power has at most linearly many bits in its exponent and base length,
up to one bit for the zero exponent. -/
theorem natSize_pow_le (B k : ℕ) :
    Nat.size (B ^ k) ≤ 1 + k * Nat.size B := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      calc
        Nat.size (B ^ k * B) ≤ Nat.size (B ^ k) + Nat.size B :=
          natSize_mul_le _ _
        _ ≤ (1 + k * Nat.size B) + Nat.size B :=
          Nat.add_le_add_right ih _
        _ = 1 + (k + 1) * Nat.size B := by ring

/-- The Cramer-style bound `k! B^k` has polynomial binary length. -/
theorem natSize_factorial_mul_pow_le (k B : ℕ) :
    Nat.size (k.factorial * B ^ k) ≤
      2 + k * (Nat.size k + Nat.size B) := by
  calc
    Nat.size (k.factorial * B ^ k) ≤
        Nat.size k.factorial + Nat.size (B ^ k) := natSize_mul_le _ _
    _ ≤ Nat.size (k ^ k) + Nat.size (B ^ k) :=
      Nat.add_le_add_right (Nat.size_le_size k.factorial_le_pow) _
    _ ≤ (1 + k * Nat.size k) + (1 + k * Nat.size B) :=
      Nat.add_le_add (natSize_pow_le k k) (natSize_pow_le B k)
    _ = 2 + k * (Nat.size k + Nat.size B) := by ring

/-- A bound using matrix size directly, without the size of its binary
representation. -/
theorem natSize_factorial_mul_pow_le_polynomial (k B : ℕ) :
    Nat.size (k.factorial * B ^ k) ≤
      2 + k * (k + Nat.size B) := by
  have hk : Nat.size k ≤ k := Nat.size_le.mpr (Nat.lt_two_pow_self)
  calc
    Nat.size (k.factorial * B ^ k) ≤
        2 + k * (Nat.size k + Nat.size B) :=
      natSize_factorial_mul_pow_le k B
    _ ≤ 2 + k * (k + Nat.size B) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.add_le_add_right hk _)) 2

end FairDivision.FE
