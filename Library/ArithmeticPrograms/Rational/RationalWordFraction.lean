import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgramArithmetic
import Mathlib.Data.Nat.Size

/-!
# Raw signed fraction arithmetic in fixed-width words

There is no integer division or rational normalization in this backend.
Reciprocal is a guarded exchange of numerator and denominator; all other
operations use the verified Boolean, addition, subtraction, multiplication,
and comparison constructors. Signs of zero are retained exactly.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalWordFraction

open RationalCircuitProgram

structure WordFraction (w : ℕ) where
  negative : Bool
  numerator : BitVec w
  denominator : BitVec w
  deriving DecidableEq

variable {w : ℕ}

def encode (a : Fraction) : WordFraction w :=
  ⟨a.negative, BitVec.ofNat w a.numerator, BitVec.ofNat w a.denominator⟩

def zero : WordFraction w := ⟨false, 0, 1⟩
def one : WordFraction w := ⟨false, 1, 1⟩
def ofBool (b : Bool) : WordFraction w := if b then one else zero

def negate (a : WordFraction w) : WordFraction w := { a with negative := !a.negative }

def add (a b : WordFraction w) : WordFraction w :=
  let A := a.numerator * b.denominator
  let B := b.numerator * a.denominator
  let same := a.negative == b.negative
  let smaller := A.ult B
  ⟨if same then a.negative else if smaller then b.negative else a.negative,
   if same then A + B else if smaller then B - A else A - B,
   a.denominator * b.denominator⟩

def sub (a b : WordFraction w) : WordFraction w := add a (negate b)

def mul (a b : WordFraction w) : WordFraction w :=
  ⟨Bool.xor a.negative b.negative, a.numerator * b.numerator,
    a.denominator * b.denominator⟩

def select (condition : Bool) (a b : WordFraction w) : WordFraction w :=
  if condition then a else b

def div (a b : WordFraction w) : WordFraction w :=
  if b.numerator == 0 then zero
  else ⟨Bool.xor a.negative b.negative, a.numerator * b.denominator,
    a.denominator * b.numerator⟩

/-- Comparisons explicitly handle both possible signs of zero. -/
def leq (a b : WordFraction w) : Bool :=
  let A := a.numerator * b.denominator
  let B := b.numerator * a.denominator
  if a.negative == b.negative then
    if a.negative then !(A.ult B) else !(B.ult A)
  else if a.negative then true else (A == 0) && (B == 0)

def less (a b : WordFraction w) : Bool :=
  let A := a.numerator * b.denominator
  let B := b.numerator * a.denominator
  if a.negative == b.negative then
    if a.negative then B.ult A else A.ult B
  else if a.negative then !((A == 0) && (B == 0)) else false

def equal (a b : WordFraction w) : Bool := leq a b && leq b a

def maximum (a b : WordFraction w) : WordFraction w := select (leq a b) b a

def minimum (a b : WordFraction w) : WordFraction w := select (leq a b) a b

def truth (a : WordFraction w) : Bool := !(a.numerator == 0)

/-- The doubled working width protects all comparison crossproducts, even
for operations whose selected output itself has much smaller width. -/
def workingWidth (W : ℕ) : ℕ := 2 * W + 4

theorem field_lt {a : Fraction} {W : ℕ} (h : a.width ≤ W) :
    a.numerator < 2 ^ W ∧ a.denominator < 2 ^ W := by
  exact ⟨Nat.size_le.mp ((le_max_left _ _).trans h),
    Nat.size_le.mp ((le_max_right _ _).trans h)⟩

theorem product_lt {a b W : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    a * b < 2 ^ workingWidth W := by
  have hprod : a * b < 2 ^ (2 * W) := by
    rw [two_mul, pow_add]
    exact (Nat.mul_le_mul_right _ ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left hb (by positivity))
  exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by unfold workingWidth; omega))

theorem cross_lt {a b : Fraction} {W : ℕ} (ha : a.width ≤ W) (hb : b.width ≤ W) :
    a.numerator * b.denominator < 2 ^ workingWidth W ∧
    b.numerator * a.denominator < 2 ^ workingWidth W :=
  ⟨product_lt (field_lt ha).1 (field_lt hb).2,
   product_lt (field_lt hb).1 (field_lt ha).2⟩

@[simp] theorem encode_zero : encode (w := w) Fraction.zero = zero := rfl
@[simp] theorem encode_one : encode (w := w) Fraction.one = one := rfl
@[simp] theorem encode_ofBool (b : Bool) : encode (w := w) (Fraction.ofBool b) = ofBool b := by
  cases b <;> rfl
@[simp] theorem negate_encode (a : Fraction) : negate (encode (w := w) a) = encode a.negate := rfl

@[simp] theorem mul_encode (a b : Fraction) :
    mul (encode (w := w) a) (encode b) = encode (a.mul b) := by
  simp [mul, encode, Fraction.mul, BitVec.ofNat_mul]

theorem ofNat_eq_zero_iff {n : ℕ} (hn : n < 2 ^ w) :
    (BitVec.ofNat w n == 0) = decide (n = 0) := by
  by_cases h : n = 0
  · simp [h]
  · have hne : BitVec.ofNat w n ≠ 0#w := by
      intro e
      apply h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] using congrArg BitVec.toNat e
    simp [h, hne]

theorem ult_ofNat {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a).ult (BitVec.ofNat w b) = decide (a < b) := by
  simp [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- Natural subtraction is only used on the branch with the larger magnitude. -/
theorem add_encode (a b : Fraction)
    (hA : a.numerator * b.denominator < 2 ^ w)
    (hB : b.numerator * a.denominator < 2 ^ w) :
    add (encode (w := w) a) (encode b) = encode (a.add b) := by
  simp only [add, encode, Fraction.add, signedSum, BitVec.ofNat_mul_ofNat]
  rw [ult_ofNat hA hB]
  by_cases hs : a.negative = b.negative
  · simp [hs, BitVec.ofNat_add]
  · by_cases hlt : a.numerator * b.denominator < b.numerator * a.denominator
    · simp [hs, hlt, BitVec.ofNat_sub_ofNat_of_le _ _ hA (Nat.le_of_lt hlt)]
    · have hle : b.numerator * a.denominator ≤ a.numerator * b.denominator := by omega
      simp [hs, hlt, BitVec.ofNat_sub_ofNat_of_le _ _ hB hle]

theorem sub_encode (a b : Fraction)
    (hA : a.numerator * b.denominator < 2 ^ w)
    (hB : b.numerator * a.denominator < 2 ^ w) :
    sub (encode (w := w) a) (encode b) = encode (a.sub b) :=
  add_encode a b.negate hA hB

theorem div_encode (a b : Fraction) (hb : b.numerator < 2 ^ w) :
    div (encode (w := w) a) (encode b) = encode (a.div b) := by
  by_cases hz : b.numerator = 0
  · simp only [div, encode, Fraction.div, hz, dif_pos, ofNat_eq_zero_iff hb,
      decide_true, if_true, zero, Fraction.zero] <;> rfl
  · have hne : BitVec.ofNat w b.numerator ≠ 0#w := by
      intro e
      apply hz
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat e
    simp [div, encode, Fraction.div, hne, hz, BitVec.ofNat_mul]

theorem truth_encode (a : Fraction) (ha : a.numerator < 2 ^ w) :
    truth (encode (w := w) a) = a.truth := by
  simp only [truth, encode, Fraction.truth, ofNat_eq_zero_iff ha, decide_not]

end FairDivision.Optimization.RationalWordFraction
