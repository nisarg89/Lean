import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgram
import Mathlib.Tactic

/-!
# Value correctness and raw binary widths of the fraction instructions

The widths concern the actual uncancelled fields stored by the program.
In particular addition charges the two crossproducts, subtraction includes
both operands even if they cancel, and zero division returns an actual
literal zero. The arithmetic circuit compiler may therefore select a fixed
width from the syntactic recurrence without relying on canonical reduction.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalCircuitProgram

open Lax109476Proofs.RationalSizeBounds

def signedValue (negative : Bool) (n : ℕ) : ℤ := if negative then -(n : ℤ) else (n : ℤ)

theorem signedValue_mul (negative : Bool) (a b : ℕ) :
    signedValue negative (a * b) = signedValue negative a * (b : ℤ) := by
  cases negative <;> simp [signedValue] <;> ring

theorem signedSum_correct (negativeA negativeB : Bool) (a b : ℕ) :
    signedValue (signedSum negativeA negativeB a b).1
      (signedSum negativeA negativeB a b).2 =
      signedValue negativeA a + signedValue negativeB b := by
  cases negativeA <;> cases negativeB <;>
    by_cases h : a < b <;> simp [signedSum, signedValue, h] <;> omega

@[simp] theorem Fraction.signedNumerator_ofRat (q : ℚ) :
    (Fraction.ofRat q).signedNumerator = q.num := by
  by_cases h : q.num < 0
  · simpa [Fraction.ofRat, Fraction.signedNumerator, h] using
      (Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt h)).symm
  · have hNonneg : 0 ≤ q.num := le_of_not_gt h
    simpa [Fraction.ofRat, Fraction.signedNumerator, h] using
      Int.natAbs_of_nonneg hNonneg

@[simp] theorem Fraction.value_ofRat (q : ℚ) : (Fraction.ofRat q).value = q := by
  rw [Fraction.value, Fraction.signedNumerator_ofRat]
  exact q.num_div_den

@[simp] theorem Fraction.signedNumerator_negate (a : Fraction) :
    a.negate.signedNumerator = -a.signedNumerator := by
  cases h : a.negative <;> simp [Fraction.negate, Fraction.signedNumerator, h]

@[simp] theorem Fraction.value_negate (a : Fraction) : a.negate.value = -a.value := by
  change (a.negate.signedNumerator : ℚ) / (a.denominator : ℚ) =
    -((a.signedNumerator : ℚ) / (a.denominator : ℚ))
  rw [Fraction.signedNumerator_negate, Int.cast_neg, neg_div]

theorem Fraction.signedNumerator_add (a b : Fraction) :
    (a.add b).signedNumerator = a.signedNumerator * (b.denominator : ℤ) +
      b.signedNumerator * (a.denominator : ℤ) := by
  have h := signedSum_correct a.negative b.negative
    (a.numerator * b.denominator) (b.numerator * a.denominator)
  rw [signedValue_mul, signedValue_mul] at h
  exact h

@[simp] theorem Fraction.value_add (a b : Fraction) : (a.add b).value = a.value + b.value := by
  have hA : (a.denominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt a.denominator_pos)
  have hB : (b.denominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt b.denominator_pos)
  rw [Fraction.value, Fraction.signedNumerator_add]
  simp only [Fraction.add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    Fraction.value]
  field_simp [hA, hB] <;> ring

@[simp] theorem Fraction.value_sub (a b : Fraction) : (a.sub b).value = a.value - b.value := by
  simp [Fraction.sub, sub_eq_add_neg]

@[simp] theorem Fraction.signedNumerator_mul (a b : Fraction) :
    (a.mul b).signedNumerator = a.signedNumerator * b.signedNumerator := by
  cases hA : a.negative <;> cases hB : b.negative <;>
    simp [Fraction.mul, Fraction.signedNumerator, hA, hB] <;> ring

@[simp] theorem Fraction.value_mul (a b : Fraction) : (a.mul b).value = a.value * b.value := by
  rw [Fraction.value, Fraction.signedNumerator_mul]
  simp [Fraction.mul, Fraction.value, div_mul_div_comm]

@[simp] theorem Fraction.value_eq_zero_iff (a : Fraction) : a.value = 0 ↔ a.numerator = 0 := by
  have hD : (a.denominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt a.denominator_pos)
  cases hSign : a.negative <;>
    simp [Fraction.value, Fraction.signedNumerator, hSign, hD]

@[simp] theorem Fraction.truth_eq_true (a : Fraction) : a.truth = true ↔ a.value ≠ 0 := by
  simp [Fraction.truth]

@[simp] theorem Fraction.value_div (a b : Fraction) : (a.div b).value = a.value / b.value := by
  by_cases hZero : b.numerator = 0
  · have hValue : b.value = 0 := (Fraction.value_eq_zero_iff b).mpr hZero
    simp [Fraction.div, hZero, hValue]
  · have hA : (a.denominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt a.denominator_pos)
    have hB : (b.denominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt b.denominator_pos)
    have hN : (b.numerator : ℚ) ≠ 0 := by exact_mod_cast hZero
    cases hSA : a.negative <;> cases hSB : b.negative <;>
      simp [Fraction.div, hZero, Fraction.value, Fraction.signedNumerator, hSA, hSB]
      <;> field_simp [hA, hB, hN] <;> ring

@[simp] theorem Fraction.value_maximum (a b : Fraction) :
    (a.maximum b).value = max a.value b.value := by
  unfold Fraction.maximum
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

@[simp] theorem Fraction.value_minimum (a b : Fraction) :
    (a.minimum b).value = min a.value b.value := by
  unfold Fraction.minimum
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

@[simp] theorem Fraction.value_select (condition left right : Fraction) :
    (Fraction.select condition left right).value =
      if condition.value ≠ 0 then left.value else right.value := by
  by_cases h : condition.numerator = 0
  · simp [Fraction.select, h, (Fraction.value_eq_zero_iff condition).mpr h]
  · simp [Fraction.select, h, (Fraction.value_eq_zero_iff condition).not.mpr h]

@[simp] theorem Fraction.width_zero : Fraction.zero.width = 1 := by
  simp [Fraction.zero, Fraction.width]

@[simp] theorem Fraction.width_one : Fraction.one.width = 1 := by
  simp [Fraction.one, Fraction.width]

@[simp] theorem Fraction.width_ofBool (b : Bool) : (Fraction.ofBool b).width = 1 := by
  cases b <;> simp [Fraction.ofBool]

@[simp] theorem Fraction.width_negate (a : Fraction) : a.negate.width = a.width := rfl

theorem Fraction.numerator_size_le_width (a : Fraction) : a.numerator.size ≤ a.width := le_max_left _ _

theorem Fraction.denominator_size_le_width (a : Fraction) : a.denominator.size ≤ a.width := le_max_right _ _

theorem Fraction.width_pos (a : Fraction) : 0 < a.width :=
  (Nat.size_pos.mpr a.denominator_pos).trans_le a.denominator_size_le_width

theorem Fraction.numerator_lt_pow_width (a : Fraction) : a.numerator < 2 ^ a.width :=
  Nat.size_le.mp a.numerator_size_le_width

theorem Fraction.denominator_lt_pow_width (a : Fraction) : a.denominator < 2 ^ a.width :=
  Nat.size_le.mp a.denominator_size_le_width

/-- One elementary product bound applied to the actual natural fields. -/
theorem mul_lt_pow_add {a b A B : ℕ} (ha : a < 2 ^ A) (hb : b < 2 ^ B) :
    a * b < 2 ^ (A + B) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_left a hb.le).trans_lt
    (Nat.mul_lt_mul_of_pos_right ha (by positivity))

theorem signedSum_magnitude_lt {negativeA negativeB : Bool} {a b W : ℕ}
    (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    (signedSum negativeA negativeB a b).2 < 2 ^ (W + 1) := by
  have hp : 0 < 2 ^ W := by positivity
  rw [pow_succ]
  unfold signedSum
  split_ifs <;> simp only
  · omega
  · have hSub := Nat.sub_le b a
    omega
  · have hSub := Nat.sub_le a b
    omega

theorem Fraction.width_add (a b : Fraction) :
    (a.add b).width ≤ a.width + b.width + 3 := by
  have hA := mul_lt_pow_add a.numerator_lt_pow_width b.denominator_lt_pow_width
  have hB := mul_lt_pow_add b.numerator_lt_pow_width a.denominator_lt_pow_width
  rw [Nat.add_comm b.width a.width] at hB
  have hN := signedSum_magnitude_lt (negativeA := a.negative) (negativeB := b.negative) hA hB
  have hD := mul_lt_pow_add a.denominator_lt_pow_width b.denominator_lt_pow_width
  have hNS := Nat.size_le.mpr hN
  have hDS := Nat.size_le.mpr hD
  apply max_le
  · exact hNS.trans (by omega)
  · exact hDS.trans (by omega)

theorem Fraction.width_sub (a b : Fraction) :
    (a.sub b).width ≤ a.width + b.width + 3 := by
  simpa [Fraction.sub] using a.width_add b.negate

theorem Fraction.width_mul (a b : Fraction) :
    (a.mul b).width ≤ a.width + b.width + 3 := by
  have hN := size_mul_le a.numerator b.numerator
  have hD := size_mul_le a.denominator b.denominator
  have haN := a.numerator_size_le_width
  have haD := a.denominator_size_le_width
  have hbN := b.numerator_size_le_width
  have hbD := b.denominator_size_le_width
  apply max_le <;> simp only [Fraction.mul] <;> omega

theorem Fraction.width_div (a b : Fraction) :
    (a.div b).width ≤ a.width + b.width + 3 := by
  by_cases h : b.numerator = 0
  · simp [Fraction.div, h]
  · have hN := size_mul_le a.numerator b.denominator
    have hD := size_mul_le a.denominator b.numerator
    have haN := a.numerator_size_le_width
    have haD := a.denominator_size_le_width
    have hbN := b.numerator_size_le_width
    have hbD := b.denominator_size_le_width
    simp only [Fraction.div, dif_neg h, Fraction.width]
    exact max_le (by omega) (by omega)

theorem Fraction.width_maximum (a b : Fraction) :
    (a.maximum b).width ≤ max a.width b.width := by
  unfold Fraction.maximum
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem Fraction.width_minimum (a b : Fraction) :
    (a.minimum b).width ≤ max a.width b.width := by
  unfold Fraction.minimum
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem Fraction.width_select (c a b : Fraction) :
    (Fraction.select c a b).width ≤ max a.width b.width := by
  unfold Fraction.select
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Every literal code node meets the shared syntactic raw-width recurrence. -/
theorem Op.eval_width_le {inputs cells : ℕ} (op : Op inputs cells)
    (input : Fin inputs → Fraction) (cell : Fin cells → Fraction)
    (W0 : ℕ) (W : Fin cells → ℕ)
    (hInput : ∀ j, (input j).width ≤ W0)
    (hCell : ∀ j ∈ op.references, (cell j).width ≤ W j) :
    (op.eval input cell).width ≤ op.widthBudget W0 W := by
  cases op with
  | literal q => simp [Op.eval, Op.widthBudget, Fraction.ofRat, Fraction.width]
  | coordinate j => exact hInput j
  | add a b =>
      have ha := hCell a (by simp [Op.references])
      have hb := hCell b (by simp [Op.references])
      change ((cell a).add (cell b)).width ≤ W a + W b + 3
      exact (Fraction.width_add (cell a) (cell b)).trans (by omega)
  | sub a b =>
      have ha := hCell a (by simp [Op.references])
      have hb := hCell b (by simp [Op.references])
      change ((cell a).sub (cell b)).width ≤ W a + W b + 3
      exact (Fraction.width_sub (cell a) (cell b)).trans (by omega)
  | mul a b =>
      have ha := hCell a (by simp [Op.references])
      have hb := hCell b (by simp [Op.references])
      change ((cell a).mul (cell b)).width ≤ W a + W b + 3
      exact (Fraction.width_mul (cell a) (cell b)).trans (by omega)
  | div a b =>
      have ha := hCell a (by simp [Op.references])
      have hb := hCell b (by simp [Op.references])
      change ((cell a).div (cell b)).width ≤ W a + W b + 3
      exact (Fraction.width_div (cell a) (cell b)).trans (by omega)
  | negate a =>
      have ha := hCell a (by simp [Op.references])
      simpa only [Op.eval, Op.widthBudget, Fraction.width_negate] using ha
  | maximum a b =>
      change ((cell a).maximum (cell b)).width ≤ max (W a) (W b)
      apply (Fraction.width_maximum (cell a) (cell b)).trans
      exact max_le_max (hCell a (by simp [Op.references])) (hCell b (by simp [Op.references]))
  | minimum a b =>
      change ((cell a).minimum (cell b)).width ≤ max (W a) (W b)
      apply (Fraction.width_minimum (cell a) (cell b)).trans
      exact max_le_max (hCell a (by simp [Op.references])) (hCell b (by simp [Op.references]))
  | leq a b => simp only [Op.eval, Op.widthBudget, Fraction.width_ofBool, le_refl]
  | less a b => simp only [Op.eval, Op.widthBudget, Fraction.width_ofBool, le_refl]
  | equal a b => simp only [Op.eval, Op.widthBudget, Fraction.width_ofBool, le_refl]
  | circuit arity gates C hScoped args =>
      simp only [Op.eval, Op.widthBudget, Fraction.width_ofBool, le_refl]
  | select c a b =>
      change (Fraction.select (cell c) (cell a) (cell b)).width ≤ max (W a) (W b)
      apply (Fraction.width_select (cell c) (cell a) (cell b)).trans
      exact max_le_max (hCell a (by simp [Op.references])) (hCell b (by simp [Op.references]))

/-- Induction follows physical address order, retaining actual raw fields. -/
theorem Program.evalCell_width_le {inputs outputs cells : ℕ} (p : Program inputs outputs cells)
    (hp : p.WellScoped) (input : Fin inputs → Fraction) (W0 : ℕ)
    (hInput : ∀ j, (input j).width ≤ W0) (i : Fin cells) :
    (p.evalCell input i).width ≤ p.widthAt W0 i := by
  induction i using WellFounded.induction (measure (fun j : Fin cells => j.val)).wf with
  | h i ih =>
      rw [Program.evalCell, Program.widthAt]
      apply Op.eval_width_le _ _ _ W0 _ hInput
      intro j hj
      have hji := hp i j hj
      simp only [dif_pos hji]
      exact ih j hji

end FairDivision.Optimization.RationalCircuitProgram
