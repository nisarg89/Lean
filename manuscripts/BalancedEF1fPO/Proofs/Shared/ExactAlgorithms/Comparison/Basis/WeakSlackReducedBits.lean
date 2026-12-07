import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedBasis
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GeneralIntegerBasisGap
import ArithmeticPrograms.WordPrograms.BinarySizeBounds

/-!
# Bit length of the reduced weak-slack Cramer determinants

This bounds the integer determinant after a common denominator has cleared
the selected rational coefficients. The matrix order is at most twice the
number of unrestricted variables; it does not grow with the weak-row count.
A separate theorem must bound the common denominator and the arithmetic
operations of determinant evaluation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A factorial-times-power determinant bound for a matrix of order at most
`2c` has bit length quadratic in `c` and linear in the coefficient bit
length. -/
theorem reducedWeakSlack_detBound_bits_le
    (k c B : ℕ) (hk : k ≤ c + c) :
    Nat.size (k.factorial * B ^ k) ≤
      2 + (c + c) * ((c + c) + Nat.size B) := by
  calc
    Nat.size (k.factorial * B ^ k) ≤
        2 + k * (k + Nat.size B) :=
      natSize_factorial_mul_pow_le_polynomial k B
    _ ≤ 2 + (c + c) * ((c + c) + Nat.size B) := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul hk (Nat.add_le_add_right hk _)) 2

/-- The actual integer determinant of a bounded reduced matrix has the
same bit-length bound. -/
theorem reducedWeakSlack_integerDet_bits_le
    {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℤ) (c B : ℕ)
    (hcard : Fintype.card I ≤ c + c)
    (hentry : ∀ i j, |C i j| ≤ (B : ℤ)) :
    Nat.size C.det.natAbs ≤
      2 + (c + c) * ((c + c) + Nat.size B) := by
  have hdet := integerBasis_det_abs_le_fintype C B hentry
  have hnat : C.det.natAbs ≤ (Fintype.card I).factorial * B ^ Fintype.card I := by
    have hdet' : ((C.det.natAbs : ℤ)) ≤
        (((Fintype.card I).factorial * B ^ Fintype.card I : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow] using hdet
    exact_mod_cast hdet'
  calc
    Nat.size C.det.natAbs ≤
        Nat.size ((Fintype.card I).factorial * B ^ Fintype.card I) :=
      Nat.size_le_size hnat
    _ ≤ 2 + (c + c) * ((c + c) + Nat.size B) :=
      reducedWeakSlack_detBound_bits_le (Fintype.card I) c B hcard

end FairDivision.FE
