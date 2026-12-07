import ArithmeticPrograms.Rational.RationalWordFraction

/-! Exact signed rational comparisons, including both encodings of zero.
The sole width obligations concern the two comparison crossproducts. -/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalWordFraction

open RationalCircuitProgram

variable {w : ℕ}

def naturalLeq (a b : Fraction) : Bool :=
  let A := a.numerator * b.denominator
  let B := b.numerator * a.denominator
  if a.negative == b.negative then
    if a.negative then decide (B ≤ A) else decide (A ≤ B)
  else if a.negative then true else decide (A = 0) && decide (B = 0)

theorem fraction_le_cross (a b : Fraction) :
    a.value ≤ b.value ↔
      a.signedNumerator * (b.denominator : ℤ) ≤ b.signedNumerator * (a.denominator : ℤ) := by
  have ha : (0 : ℚ) < a.denominator := by exact_mod_cast a.denominator_pos
  have hb : (0 : ℚ) < b.denominator := by exact_mod_cast b.denominator_pos
  simp only [Fraction.value]
  rw [div_le_div_iff₀ ha hb]
  norm_cast

theorem naturalLeq_correct (a b : Fraction) : naturalLeq a b = decide (a.value ≤ b.value) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, fraction_le_cross]
  have ha : (0 : ℤ) < a.denominator := by exact_mod_cast a.denominator_pos
  have hb : (0 : ℤ) < b.denominator := by exact_mod_cast b.denominator_pos
  have hA : (0 : ℤ) ≤ (a.numerator : ℤ) * b.denominator := by positivity
  have hB : (0 : ℤ) ≤ (b.numerator : ℤ) * a.denominator := by positivity
  cases hsA : a.negative <;> cases hsB : b.negative
  · simpa [naturalLeq, Fraction.signedNumerator, hsA, hsB] using
      (show (a.numerator*b.denominator ≤ b.numerator*a.denominator ↔
        (a.numerator:ℤ)*b.denominator ≤ (b.numerator:ℤ)*a.denominator) by norm_cast)
  · simp only [naturalLeq, hsA, hsB, Fraction.signedNumerator]
    change (decide (a.numerator*b.denominator=0) && decide (b.numerator*a.denominator=0)) = true ↔
      (a.numerator:ℤ)*b.denominator ≤ -(b.numerator:ℤ)*a.denominator
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,neg_mul]
    constructor
    · rintro ⟨hAz,hBz⟩
      have hAz' : (a.numerator:ℤ)*b.denominator=0 := by exact_mod_cast hAz
      have hBz' : (b.numerator:ℤ)*a.denominator=0 := by exact_mod_cast hBz
      omega
    · intro h
      have hAz' : (a.numerator:ℤ)*b.denominator=0 := by omega
      have hBz' : (b.numerator:ℤ)*a.denominator=0 := by omega
      exact ⟨by exact_mod_cast hAz', by exact_mod_cast hBz'⟩
  · simp [naturalLeq, Fraction.signedNumerator, hsA, hsB]
    nlinarith
  · simp [naturalLeq, Fraction.signedNumerator, hsA, hsB]
    omega

theorem leq_encode (a b : Fraction)
    (hA : a.numerator * b.denominator < 2 ^ w)
    (hB : b.numerator * a.denominator < 2 ^ w) :
    leq (encode (w := w) a) (encode b) = decide (a.value ≤ b.value) := by
  rw [← naturalLeq_correct]
  simp only [leq, encode, naturalLeq, BitVec.ofNat_mul_ofNat]
  rw [ult_ofNat hA hB, ult_ofNat hB hA, ofNat_eq_zero_iff hA, ofNat_eq_zero_iff hB]
  cases ha : a.negative <;> cases hb : b.negative <;> simp [ha,hb] <;> apply Bool.eq_iff_iff.mpr <;> simp

theorem less_eq_not_reverse_leq (a b : WordFraction w) : less a b = !(leq b a) := by
  cases ha : a.negative <;> cases hb : b.negative <;>
    simp [less,leq,ha,hb,Bool.and_comm]

theorem less_encode (a b : Fraction)
    (hA : a.numerator * b.denominator < 2 ^ w)
    (hB : b.numerator * a.denominator < 2 ^ w) :
    less (encode (w := w) a) (encode b) = decide (a.value < b.value) := by
  rw [less_eq_not_reverse_leq, leq_encode b a hB hA, Bool.eq_iff_iff]
  simp

theorem equal_encode (a b : Fraction)
    (hA : a.numerator * b.denominator < 2 ^ w)
    (hB : b.numerator * a.denominator < 2 ^ w) :
    equal (encode (w := w) a) (encode b) = decide (a.value = b.value) := by
  rw [equal, leq_encode a b hA hB, leq_encode b a hB hA]
  simp [le_antisymm_iff]

theorem maximum_encode (a b : Fraction)
    (hA : a.numerator * b.denominator < 2 ^ w)
    (hB : b.numerator * a.denominator < 2 ^ w) :
    maximum (encode (w := w) a) (encode b) = encode (a.maximum b) := by
  simp only [maximum, select, leq_encode a b hA hB, Fraction.maximum]
  by_cases h : a.value ≤ b.value <;> simp [h]

theorem minimum_encode (a b : Fraction)
    (hA : a.numerator * b.denominator < 2 ^ w)
    (hB : b.numerator * a.denominator < 2 ^ w) :
    minimum (encode (w := w) a) (encode b) = encode (a.minimum b) := by
  simp only [minimum, select, leq_encode a b hA hB, Fraction.minimum]
  by_cases h : a.value ≤ b.value <;> simp [h]

end FairDivision.Optimization.RationalWordFraction
