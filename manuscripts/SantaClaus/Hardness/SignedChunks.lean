import Mathlib

/-! Signed chunk conservation for integer lists and subset sum. Each selected
value contributes its signed digit in the current chunk. The array d carries
running digits down the columns, and c carries a correction across each row. -/
noncomputable section
namespace SantaClaus.SignedChunks
open Finset

def high (b j : ℕ) (z : ℤ) := z.sign * ((z.natAbs / b^j : ℕ) : ℤ)
def digit (b j : ℕ) (z : ℤ) := z.sign * ((z.natAbs / b^j % b : ℕ) : ℤ)
def read (t b : ℕ) (d : ℕ → ℤ) : ℤ := ∑ j ∈ range t, (b : ℤ)^j * d j
def partialSum (S : ℕ) (v : ℕ → ℕ → ℤ) (i : ℕ) :=
  ∑ h ∈ range i, ∑ r ∈ range S, v h r
def row (S b : ℕ) (v : ℕ → ℕ → ℤ) (i j : ℕ) :=
  ∑ r ∈ range S, digit b j (v i r)

def Cell (t S b : ℕ) (v d c : ℕ → ℕ → ℤ) (i j : ℕ) : Prop :=
  (i = 0 → d i j = 0) ∧ (i+1 = t → d (i+1) j = 0) ∧
  (j = 0 → c i j = 0) ∧ (j+1 = t → c i (j+1) = 0) ∧
  d i j + row S b v i j + c i j = d (i+1) j + b*c i (j+1)

def digits (S b : ℕ) (v : ℕ → ℕ → ℤ) (i j : ℕ) :=
  digit b j (partialSum S v i)

def carry (S b : ℕ) (v : ℕ → ℕ → ℤ) (i j : ℕ) :=
  high b j (partialSum S v (i+1)) - high b j (partialSum S v i) -
    ∑ r ∈ range S, high b j (v i r)

variable {b S t M i j : ℕ} {v d c : ℕ → ℕ → ℤ}

-- uses:
theorem high_zero (b : ℕ) (z : ℤ) : high b 0 z = z := by
  simp only [high, pow_zero, Nat.div_one, Int.sign_mul_natAbs]

-- uses:
theorem high_last {z : ℤ} (h : z.natAbs < b^t) : high b t z = 0 := by
  simp [high, Nat.div_eq_of_lt h]

-- uses:
theorem high_step (b j : ℕ) (z : ℤ) :
    high b j z = digit b j z + b*high b (j+1) z := by
  have h : ((z.natAbs / b^j % b : ℕ) : ℤ) + (b : ℤ)*((z.natAbs / b^j / b : ℕ) : ℤ) =
      ((z.natAbs / b^j : ℕ) : ℤ) := by exact_mod_cast Nat.mod_add_div (z.natAbs / b^j) b
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at h
  unfold high digit
  linear_combination -z.sign * h

-- uses:
theorem digit_bound (hb : 0 < b) (j : ℕ) (z : ℤ) : |digit b j z| < b := by
  have h : ((z.natAbs / b^j % b : ℕ) : ℤ) < b := by exact_mod_cast Nat.mod_lt _ hb
  rcases lt_trichotomy z 0 with hz|hz|hz
  · rw [digit, Int.sign_eq_neg_one_of_neg hz,neg_one_mul,abs_neg,abs_of_nonneg (by positivity)]
    exact h
  · subst z
    simp [digit,hb]
  · rw [digit,Int.sign_eq_one_of_pos hz,one_mul,abs_of_nonneg (by positivity)]
    exact h

-- uses:
theorem telescope (b t : ℕ) (h : ℕ → ℤ) :
    (∑ j ∈ range t, (b : ℤ)^j * (h j - b*h (j+1))) = h 0 - (b : ℤ)^t*h t := by
  have hsum := Finset.sum_range_sub' (fun j => (b : ℤ)^j*h j) t
  simp only [pow_zero,one_mul] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

-- uses: high_zero high_last high_step telescope
theorem read_digits {z : ℤ} (h : z.natAbs < b^t) :
    read t b (fun j => digit b j z) = z := by
  have eq (j : ℕ) : digit b j z = high b j z - b*high b (j+1) z := by
    linear_combination -(high_step b j z)
  change (∑ j ∈ range t, (b : ℤ)^j * digit b j z) = z
  simp only [eq]
  exact (telescope b t (fun i => high b i z)).trans (by simp only [high_zero,high_last h,mul_zero,sub_zero])

-- uses: read_digits
theorem read_row (h : ∀ r < S, (v i r).natAbs < b^t) :
    read t b (row S b v i) = ∑ r ∈ range S, v i r := by
  unfold read row
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  exact read_digits (h r (mem_range.mp hr))

-- uses: telescope read_row
theorem read_step (ht : 0 < t) (h : ∀ r < S, (v i r).natAbs < b^t)
    (hc : ∀ j < t, Cell t S b v d c i j) :
    read t b (d (i+1)) = read t b (d i) + ∑ r ∈ range S, v i r := by
  have h₀ := (hc 0 ht).2.2.1 rfl
  have h₁ : c i t = 0 := by
    have hz := (hc (t-1) (by omega)).2.2.2.1 (by omega)
    rwa [Nat.sub_add_cancel ht] at hz
  have he (j : ℕ) (hj : j < t) :
      d (i+1) j = d i j + row S b v i j + (c i j - b*c i (j+1)) := by
    linarith only [(hc j hj).2.2.2.2]
  have hr := telescope b t (c i)
  rw [h₀,h₁,mul_zero,sub_zero] at hr
  rw [← read_row h]
  unfold read
  calc
    _ = ∑ j ∈ range t, (b : ℤ)^j * (d i j + row S b v i j +
        (c i j - b*c i (j+1))) :=
      sum_congr rfl fun j hj => congrArg ((b : ℤ)^j * ·) (he j (mem_range.mp hj))
    _ = _ := by
      simp only [mul_add, sum_add_distrib, hr, add_zero]

-- uses: read_step
theorem sound (ht : 0 < t) (h : ∀ i < t, ∀ r < S, (v i r).natAbs < b^t)
    (hc : ∀ i < t, ∀ j < t, Cell t S b v d c i j) : partialSum S v t = 0 := by
  have h₀ : read t b (d 0) = 0 := by
    exact sum_eq_zero (fun j hj => by rw [(hc 0 ht j (mem_range.mp hj)).1 rfl,mul_zero])
  have h₁ : read t b (d t) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hz := (hc (t-1) (by omega) j (mem_range.mp hj)).2.1 (by omega)
    rw [Nat.sub_add_cancel ht] at hz
    rw [hz,mul_zero]
  have he : partialSum S v t =
      ∑ i ∈ range t, (read t b (d (i+1)) - read t b (d i)) := by
    apply sum_congr rfl
    intro i hi
    have hr := read_step ht (h i (mem_range.mp hi)) (hc i (mem_range.mp hi))
    exact (sub_eq_iff_eq_add'.mpr hr).symm
  rw [he,Finset.sum_range_sub (fun i => read t b (d i)),h₁,h₀,sub_self]

-- uses:
theorem sum_bound {n : ℕ} {f : ℕ → ℤ} {R : ℤ} (h : ∀ j < n, |f j| ≤ R) :
    |∑ j ∈ range n, f j| ≤ n * R := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h' := sum_le_sum (s := range n) (f := fun j => |f j|) (g := fun _ => R)
    (fun j hj => h j (mem_range.mp hj))
  simpa only [sum_const, card_range, nsmul_eq_mul] using h'

-- uses: sum_bound
theorem partial_bound (h : ∀ i < t, ∀ r < S, (v i r).natAbs ≤ M)
    (hi : i ≤ t) : (partialSum S v i).natAbs ≤ t*S*M := by
  have h' : ∀ a < i, |∑ r ∈ range S, v a r| ≤ (S : ℤ)*M := by
    intro a ha
    apply sum_bound
    intro j hj
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h a (ha.trans_le hi) j hj
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  exact (sum_bound h').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity))

-- uses: high_zero
theorem carry_zero (b S i : ℕ) (v : ℕ → ℕ → ℤ) : carry S b v i 0 = 0 := by
  simp only [carry,high_zero,partialSum,sum_range_succ]
  ring

-- uses: high_step
theorem carry_step (S b : ℕ) (v : ℕ → ℕ → ℤ) (i j : ℕ) :
    digits S b v i j + row S b v i j + carry S b v i j =
      digits S b v (i+1) j + b * carry S b v i (j+1) := by
  have he (q : ℤ) : high b j q = digit b j q + (b : ℤ)*high b (j+1) q := high_step b j q
  simp only [digits,row,carry,he,sum_add_distrib,← mul_sum]
  ring

-- uses: sum_bound digit_bound carry_zero carry_step
theorem carry_bound (hb : 0 < b) (S : ℕ) (v : ℕ → ℕ → ℤ) (i j : ℕ) :
    |carry S b v i j| ≤ (S : ℤ)+2 := by
  induction j with
  | zero => simp [carry_zero]; omega
  | succ j ih =>
    have h (z : ℤ) : |digit b j z| ≤ (b : ℤ)-1 := by
      have := digit_bound hb j z
      omega
    have hl : |digits S b v i j| ≤ (b : ℤ)-1 := h _
    have hr : |digits S b v (i+1) j| ≤ (b : ℤ)-1 := h _
    have hs : |row S b v i j| ≤ (S : ℤ)*(b-1) :=
      sum_bound (fun r _ => h (v i r))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (b : ℤ))
    nth_rw 1 [← abs_of_nonneg (by positivity : 0 ≤ (b : ℤ))]
    rw [← abs_mul,abs_le]
    have he := carry_step S b v i j
    rw [abs_le] at hl hr hs ih
    constructor <;> linarith

-- uses: partial_bound carry_zero carry_step high_last
theorem complete (h : ∀ i < t, ∀ r < S, (v i r).natAbs ≤ M)
    (hM : M < b^t) (hT : t*S*M < b^t) (hz : partialSum S v t = 0)
    (hi : i < t) (hj : j < t) :
    Cell t S b v (digits S b v) (carry S b v) i j := by
  have hp (k : ℕ) (hk : k ≤ t) : high b t (partialSum S v k) = 0 :=
    high_last ((partial_bound h hk).trans_lt hT)
  refine ⟨?_,?_,?_,?_,carry_step S b v i j⟩
  · rintro rfl
    simp [digits,partialSum,digit]
  · intro he
    simp [digits,he,hz,digit]
  · rintro rfl
    exact carry_zero b S i v
  · intro he
    rw [he,carry,hp _ hi,hp _ hi.le]
    have hh : ∀ r ∈ range S, high b t (v i r) = 0 :=
      fun r hr => high_last ((h i hi r (mem_range.mp hr)).trans_lt hM)
    rw [Finset.sum_eq_zero hh]
    ring

end SantaClaus.SignedChunks
