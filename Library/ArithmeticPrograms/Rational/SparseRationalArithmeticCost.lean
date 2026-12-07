import ArithmeticPrograms.Rational.RationalGridOutputBits

/-!
# Charged exact-rational leaves for sparse polynomial evaluation

This instruments the *existing* `Rat` addition and multiplication used by
CompPoly's `CMvPolynomial.eval₂` and `partialEvalFirst`; it does not implement
another rational field.  `SparseRatTrace` charges one ring operation per leaf.
The bit bounds include the unreduced cross-products and numerator/denominator
that an exact rational operation must handle, and bound its canonical result.
They do not yet charge gcd normalization or sparse-map traversal.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Canonical numerator-plus-denominator binary height. -/
def sparseRatBits (q : ℚ) : ℕ :=
  Nat.size q.num.natAbs + Nat.size q.den

/-- The ordinary unreduced numerator of `a+b`. -/
def sparseRatAddRawNum (a b : ℚ) : ℤ :=
  a.num * (b.den : ℤ) + b.num * (a.den : ℤ)

/-- The positive unreduced denominator of `a+b`. -/
def sparseRatAddRawDen (a b : ℚ) : ℕ := a.den * b.den

/-- The ordinary unreduced numerator of `a*b`. -/
def sparseRatMulRawNum (a b : ℚ) : ℤ := a.num * b.num

/-- The positive unreduced denominator of `a*b`. -/
def sparseRatMulRawDen (a b : ℚ) : ℕ := a.den * b.den

private theorem sparseRatAddRawDen_pos (a b : ℚ) :
    0 < sparseRatAddRawDen a b :=
  Nat.mul_pos a.den_pos b.den_pos

private theorem sparseRatMulRawDen_pos (a b : ℚ) :
    0 < sparseRatMulRawDen a b :=
  Nat.mul_pos a.den_pos b.den_pos

/-- The raw addition fraction is exactly the existing `Rat` addition. -/
theorem sparseRatAdd_eq_raw (a b : ℚ) :
    a + b = (sparseRatAddRawNum a b : ℚ) / sparseRatAddRawDen a b := by
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  unfold sparseRatAddRawNum sparseRatAddRawDen
  push_cast
  field_simp [ha, hb] <;> ring

/-- The raw multiplication fraction is exactly the existing `Rat` multiplication. -/
theorem sparseRatMul_eq_raw (a b : ℚ) :
    a * b = (sparseRatMulRawNum a b : ℚ) / sparseRatMulRawDen a b := by
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  unfold sparseRatMulRawNum sparseRatMulRawDen
  push_cast
  field_simp [ha, hb] <;> ring

/-- All raw integers formed by addition have polynomial binary height in the
input heights.  The extra bit covers the sum of two cross-products. -/
theorem sparseRatAdd_raw_bits (a b : ℚ) :
    Nat.size (sparseRatAddRawNum a b).natAbs +
      Nat.size (sparseRatAddRawDen a b) ≤
        1 + 2 * (sparseRatBits a + sparseRatBits b) := by
  have hnum : (sparseRatAddRawNum a b).natAbs ≤
      a.num.natAbs * b.den + b.num.natAbs * a.den := by
    simpa [sparseRatAddRawNum, Int.natAbs_mul, Int.natAbs_natCast] using
      (Int.natAbs_add_le (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ)))
  have hnumBits : Nat.size (sparseRatAddRawNum a b).natAbs ≤
      Nat.size a.num.natAbs + Nat.size b.den +
        Nat.size b.num.natAbs + Nat.size a.den + 1 := by
    calc
      Nat.size (sparseRatAddRawNum a b).natAbs ≤
          Nat.size (a.num.natAbs * b.den + b.num.natAbs * a.den) :=
        Nat.size_le_size hnum
      _ ≤ Nat.size (a.num.natAbs * b.den) +
          Nat.size (b.num.natAbs * a.den) + 1 :=
        natSize_add_le _ _
      _ ≤ Nat.size a.num.natAbs + Nat.size b.den +
          Nat.size b.num.natAbs + Nat.size a.den + 1 := by
        have h₁ := natSize_mul_le a.num.natAbs b.den
        have h₂ := natSize_mul_le b.num.natAbs a.den
        omega
  have hdenBits : Nat.size (sparseRatAddRawDen a b) ≤
      Nat.size a.den + Nat.size b.den := by
    exact natSize_mul_le a.den b.den
  unfold sparseRatBits
  omega

/-- All raw integers formed by multiplication have additive binary height. -/
theorem sparseRatMul_raw_bits (a b : ℚ) :
    Nat.size (sparseRatMulRawNum a b).natAbs +
      Nat.size (sparseRatMulRawDen a b) ≤
        sparseRatBits a + sparseRatBits b := by
  have hnum : Nat.size (sparseRatMulRawNum a b).natAbs ≤
      Nat.size a.num.natAbs + Nat.size b.num.natAbs := by
    simpa [sparseRatMulRawNum, Int.natAbs_mul] using
      (natSize_mul_le a.num.natAbs b.num.natAbs)
  have hden : Nat.size (sparseRatMulRawDen a b) ≤
      Nat.size a.den + Nat.size b.den := natSize_mul_le _ _
  unfold sparseRatBits
  omega

/-- Canonical `Rat` normalization does not increase the above raw bit bounds. -/
theorem sparseRatAdd_bits (a b : ℚ) :
    sparseRatBits (a + b) ≤
      1 + 2 * (sparseRatBits a + sparseRatBits b) := by
  exact (rational_num_den_size_le_raw _ _ _
    (sparseRatAddRawDen_pos a b) (sparseRatAdd_eq_raw a b)).trans
      (sparseRatAdd_raw_bits a b)

/-- Canonical product bit height is additive in operand bit heights. -/
theorem sparseRatMul_bits (a b : ℚ) :
    sparseRatBits (a * b) ≤ sparseRatBits a + sparseRatBits b := by
  exact (rational_num_den_size_le_raw _ _ _
    (sparseRatMulRawDen_pos a b) (sparseRatMul_eq_raw a b)).trans
      (sparseRatMul_raw_bits a b)

/-- Instrumentation of the rational leaves, with a running peak canonical
height.  This wraps existing `Rat` operations without replacing them. -/
structure SparseRatTrace where
  value : ℚ
  additions : ℕ
  multiplications : ℕ
  peakBits : ℕ

namespace SparseRatTrace

/-- The input value is read without a charged arithmetic operation. -/
def pure (q : ℚ) : SparseRatTrace :=
  ⟨q, 0, 0, sparseRatBits q⟩

/-- One charged use of the existing rational addition operation. -/
def add (x y : SparseRatTrace) : SparseRatTrace :=
  ⟨x.value + y.value, x.additions + y.additions + 1,
    x.multiplications + y.multiplications,
    max (max x.peakBits y.peakBits) (sparseRatBits (x.value + y.value))⟩

/-- One charged use of the existing rational multiplication operation. -/
def mul (x y : SparseRatTrace) : SparseRatTrace :=
  ⟨x.value * y.value, x.additions + y.additions,
    x.multiplications + y.multiplications + 1,
    max (max x.peakBits y.peakBits) (sparseRatBits (x.value * y.value))⟩

@[simp] theorem pure_value (q : ℚ) : (pure q).value = q := rfl
@[simp] theorem add_value (x y : SparseRatTrace) :
    (add x y).value = x.value + y.value := rfl
@[simp] theorem mul_value (x y : SparseRatTrace) :
    (mul x y).value = x.value * y.value := rfl
@[simp] theorem add_additions (x y : SparseRatTrace) :
    (add x y).additions = x.additions + y.additions + 1 := rfl
@[simp] theorem mul_multiplications (x y : SparseRatTrace) :
    (mul x y).multiplications = x.multiplications + y.multiplications + 1 := rfl

/-- The peak of a fresh input is exactly its canonical height. -/
@[simp] theorem pure_peakBits (q : ℚ) :
    (pure q).peakBits = sparseRatBits q := rfl

/-- The addition trace covers the new rational result. -/
theorem add_value_bits_le_peak (x y : SparseRatTrace) :
    sparseRatBits ((add x y).value) ≤ (add x y).peakBits := by
  exact le_max_right _ _

/-- The multiplication trace covers the new rational result. -/
theorem mul_value_bits_le_peak (x y : SparseRatTrace) :
    sparseRatBits ((mul x y).value) ≤ (mul x y).peakBits := by
  exact le_max_right _ _

end SparseRatTrace

end FairDivision.FE
