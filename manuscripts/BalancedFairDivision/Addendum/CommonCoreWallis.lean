import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Squared Wallis estimates for the large-core case of `commonlower`. -/

namespace BalancedFairDivision.Addendum.CommonCoreWallis

private noncomputable def normalized (half : ℕ) : ℝ :=
  (half.centralBinom : ℝ) / 4 ^ half

private theorem normalized_pos (half : ℕ) : 0 < normalized half :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos half) (by positivity)

private theorem normalized_succ (half : ℕ) :
    normalized (half + 1) = ((2 * (half : ℝ) + 1) / (2 * half + 2)) * normalized half := by
  have hrec := Nat.succ_mul_centralBinom_succ half
  have hrecReal : ((half : ℝ) + 1) * ((half + 1).centralBinom : ℝ) =
      2 * (2 * (half : ℝ) + 1) * (half.centralBinom : ℝ) := by exact_mod_cast hrec
  have hnonneg : 0 ≤ (half : ℝ) := Nat.cast_nonneg _
  unfold normalized
  rw [pow_succ]
  field_simp
  linear_combination 2 * hrecReal

theorem centralBinom_wallis_upper_sq (half : ℕ) :
    (2 * (half : ℝ) + 1) * ((half.centralBinom : ℝ) / 4 ^ half) ^ 2 ≤ 1 := by
  change (2 * (half : ℝ) + 1) * normalized half ^ 2 ≤ 1
  induction half with
  | zero => norm_num [normalized]
  | succ half ih =>
    have hnonneg : 0 ≤ (half : ℝ) := Nat.cast_nonneg _
    have hstep : (2 * ((half : ℝ) + 1) + 1) *
        ((2 * (half : ℝ) + 1) / (2 * half + 2)) ^ 2 ≤ 2 * half + 1 := by
      rw [div_pow, ← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    rw [Nat.cast_succ, normalized_succ, mul_pow, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep (sq_nonneg _)).trans ih

theorem centralBinom_wallis_lower_sq (half : ℕ) (hhalf : 0 < half) :
    1 ≤ 4 * (half : ℝ) * ((half.centralBinom : ℝ) / 4 ^ half) ^ 2 := by
  change 1 ≤ 4 * (half : ℝ) * normalized half ^ 2
  obtain ⟨half, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hhalf.ne'
  induction half with
  | zero => norm_num [normalized, Nat.centralBinom, Nat.choose]
  | succ half ih =>
    have hnonneg : 0 ≤ ((half + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep : 4 * ((half + 1 : ℕ) : ℝ) ≤ 4 * (((half + 1 : ℕ) : ℝ) + 1) *
        ((2 * ((half + 1 : ℕ) : ℝ) + 1) / (2 * ((half + 1 : ℕ) : ℝ) + 2)) ^ 2 := by
      rw [div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).2
      nlinarith
    rw [Nat.cast_succ (half + 1), normalized_succ, mul_pow, ← mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_right hstep (sq_nonneg _))

/-- The manuscript's uniform-core ratio, with per-agent core size `2 * half`. -/
theorem uniform_choose_ratio_le (n half : ℕ) (hn : 0 < n) (hhalf : 0 < half) :
    (((2 * half).choose half : ℝ) ^ n) / ((2 * (n * half)).choose (n * half) : ℝ) ≤
      Real.sqrt (4 * (n : ℝ) * half) / (2 * (half : ℝ) + 1) ^ ((n : ℝ) / 2) := by
  have htotal : 0 < n * half := Nat.mul_pos hn hhalf
  have hupper : normalized half ≤ 1 / Real.sqrt (2 * (half : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity)).2
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm, one_pow]
    exact centralBinom_wallis_upper_sq half
  have hlower : 1 / Real.sqrt (4 * ((n * half : ℕ) : ℝ)) ≤ normalized (n * half) := by
    apply (div_le_iff₀ (by positivity)).2
    apply le_of_sq_le_sq _ (mul_nonneg (normalized_pos _).le (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm, one_pow]
    exact centralBinom_wallis_lower_sq (n * half) htotal
  have hscale : (4 : ℝ) ^ (n * half) = (4 ^ half) ^ n := by
    rw [Nat.mul_comm n half, pow_mul]
  have hpow : Real.sqrt (2 * (half : ℝ) + 1) ^ n =
      (2 * (half : ℝ) + 1) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  calc
    _ = normalized half ^ n / normalized (n * half) := by
      unfold normalized
      simp only [← Nat.centralBinom_eq_two_mul_choose]
      rw [div_pow, hscale, div_div_div_cancel_right₀ (by positivity)]
    _ ≤ (1 / Real.sqrt (2 * (half : ℝ) + 1)) ^ n /
        (1 / Real.sqrt (4 * ((n * half : ℕ) : ℝ))) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (normalized_pos half).le hupper n)
        (by positivity) hlower
    _ = _ := by
      rw [div_pow, one_pow, div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul, hpow]
      simp only [Nat.cast_mul, mul_assoc]

end BalancedFairDivision.Addendum.CommonCoreWallis
