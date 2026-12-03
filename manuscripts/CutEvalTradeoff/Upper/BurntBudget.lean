import CutEvalTradeoff.Statements
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Integer phase parameters and amortized costs for burnt-cake routing. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper.BurntBudget

def exponent (k : ℕ) : ℕ := Nat.log 16 k

def threshold (k : ℕ) : ℕ := 8 ^ exponent k

def reserve (k : ℕ) : ℕ := k / threshold k + 1

def depth (k : ℕ) : ℕ := 32 * (exponent k + 1)

private theorem exponent_base {k : ℕ} (hk : 0 < k) : 16 ^ exponent k ≤ k :=
  Nat.pow_log_le_self 16 hk.ne'

private theorem exponent_top (k : ℕ) : k < 16 ^ (exponent k + 1) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 16) k

private theorem threshold_pos (k : ℕ) : 0 < threshold k := by unfold threshold; positivity

private theorem reserve_scale (k : ℕ) : reserve k ≤ 16 * 2 ^ exponent k := by
  have hTop := exponent_top k
  have hPow : 16 ^ (exponent k + 1) = (16 * 2 ^ exponent k) * threshold k := by
    rw [pow_succ', threshold, mul_assoc, ← mul_pow]
    norm_num
  have hQ : k / threshold k < 16 * 2 ^ exponent k :=
    (Nat.div_lt_iff_lt_mul (threshold_pos k)).mpr (hPow ▸ hTop)
  exact Nat.succ_le_of_lt hQ

theorem parameters (k : ℕ) (h : 2 ≤ exponent k) :
    0 < threshold k ∧ 0 < reserve k ∧ reserve k ≤ threshold k ∧ 2 * reserve k ≤ k := by
  have hk : 0 < k := by
    by_contra! hk
    have he : k = 0 := by omega
    simp [he, exponent] at h
  have hScale := reserve_scale k
  have hPow : 16 ≤ 4 ^ exponent k :=
    Nat.pow_le_pow_right (by decide : 0 < 4) h
  have hR : reserve k ≤ threshold k :=
    hScale.trans ((Nat.mul_le_mul_right (2 ^ exponent k) hPow).trans_eq (by
      unfold threshold
      rw [← mul_pow]
      norm_num))
  have hTwo : 2 ≤ 2 ^ exponent k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ exponent k by omega)
  have hH : 2 * threshold k ≤ 16 ^ exponent k := by
    have hh := Nat.mul_le_mul_right (threshold k) hTwo
    have he : 2 ^ exponent k * threshold k = 16 ^ exponent k := by
      unfold threshold
      rw [← mul_pow]
      norm_num
    rwa [he] at hh
  refine ⟨threshold_pos k, by simp [reserve], hR, ?_⟩
  exact (Nat.mul_le_mul_left 2 hR).trans (hH.trans (exponent_base hk))

theorem shrink {k l : ℕ} (h : 0 < l) (hl : l ≤ threshold k) :
    4 * exponent l ≤ 3 * exponent k := by
  have hp := (exponent_base h).trans hl
  change 16 ^ exponent l ≤ 8 ^ exponent k at hp
  have h' : (2 : ℕ) ^ (4 * exponent l) ≤ 2 ^ (3 * exponent k) := by
    simpa only [pow_mul, show (2 : ℕ) ^ 4 = 16 by decide, show (2 : ℕ) ^ 3 = 8 by decide] using hp
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h'

theorem reserve_decay (k : ℕ) (h : 2 ≤ exponent k) :
    (3 / 4 : ℝ) ^ depth k * (reserve k : ℝ) * k ≤ 1 := by
  let q := exponent k + 1
  have hk : (k : ℝ) ≤ (16 : ℝ) ^ q := by exact_mod_cast (exponent_top k).le
  have hRes := (parameters k h).2.2.2
  have hr : (reserve k : ℝ) ≤ k := by exact_mod_cast (show reserve k ≤ k by omega)
  have hD : (3 / 4 : ℝ) ^ depth k ≤ ((16 : ℝ) ^ q)⁻¹ * ((16 : ℝ) ^ q)⁻¹ := by
    have hp : (3 / 4 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) := by norm_num
    have hp' := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 4 : ℝ) ^ 4) hp (8 * q)
    calc
      _ = ((3 / 4 : ℝ) ^ 4) ^ (8 * q) := by
        unfold depth q
        rw [← pow_mul]
        congr 1
        omega
      _ ≤ (1 / 2 : ℝ) ^ (8 * q) := hp'
      _ = ((16 : ℝ) ^ q)⁻¹ * ((16 : ℝ) ^ q)⁻¹ := by
        rw [pow_mul, show (1 / 2 : ℝ) ^ 8 = 16⁻¹ * 16⁻¹ by norm_num, mul_pow, inv_pow]
  let v := (16 : ℝ) ^ q
  have hv : 0 < v := by unfold v; positivity
  have hmult : (reserve k : ℝ) * k ≤ v * v :=
    mul_le_mul (hr.trans hk) hk (Nat.cast_nonneg k) hv.le
  calc
    _ = (3 / 4 : ℝ) ^ depth k * ((reserve k : ℝ) * k) := by ring
    _ ≤ (v⁻¹ * v⁻¹) * (v * v) :=
      mul_le_mul hD hmult (by positivity) (by positivity)
    _ = 1 := by field_simp [hv.ne']

private theorem real_level_pos (q : ℕ) : 0 < (2 : ℝ) ^ q := by positivity

private theorem pow_two_square (q : ℕ) : ((2 : ℝ) ^ q) ^ 2 = (4 : ℝ) ^ q := by
  rw [← pow_mul, mul_comm q 2, pow_mul]
  norm_num

private theorem pow_two_cube (q : ℕ) : ((2 : ℝ) ^ q) ^ 3 = (8 : ℝ) ^ q := by
  rw [← pow_mul, mul_comm q 3, pow_mul]
  norm_num

private theorem exponent_nonzero {k : ℕ} (h : 2 ≤ exponent k) : 0 < k := by
  by_contra! hK
  have he : k = 0 := by omega
  simp [he, exponent] at h

private theorem level_size_le (q : ℕ) : (q : ℝ) + 1 ≤ (2 : ℝ) ^ q := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := q))

theorem phase_cut_cost (k : ℕ) (_ : 2 ≤ exponent k) :
    (depth k * reserve k * (k / threshold k) : ℕ) ≤
      512 * (k : ℝ) / (2 : ℝ) ^ exponent k := by
  let q := exponent k
  let A := (2 : ℝ) ^ q
  have hA : 0 < A := real_level_pos q
  have hStep : (depth k : ℝ) ≤ 32 * A := by
    unfold depth
    push_cast
    exact mul_le_mul_of_nonneg_left (level_size_le q) (by norm_num)
  have hRes : (reserve k : ℝ) ≤ 16 * A := by
    change (reserve k : ℝ) ≤ 16 * (2 : ℝ) ^ exponent k
    exact_mod_cast reserve_scale k
  have hH : (threshold k : ℝ) = A ^ 3 := by
    dsimp [A, threshold, q]
    push_cast
    exact (pow_two_cube _).symm
  have hHR : (0 : ℝ) < threshold k := by rw [hH]; positivity
  have hCover : ((k / threshold k : ℕ) : ℝ) ≤ (k : ℝ) / (threshold k : ℝ) := by
    apply (le_div_iff₀ hHR).mpr
    exact_mod_cast Nat.div_mul_le_self k (threshold k)
  have hDR : (depth k : ℝ) * (reserve k : ℝ) ≤ (32 * A) * (16 * A) :=
    mul_le_mul hStep hRes (Nat.cast_nonneg _) (by positivity)
  push_cast
  calc
    _ ≤ ((32 * A) * (16 * A)) * ((k : ℝ) / (threshold k : ℝ)) :=
      mul_le_mul hDR hCover (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [hH]; change _ = 512 * (k : ℝ) / A; field_simp; ring

theorem phase_eval_cost (k : ℕ) (h : 2 ≤ exponent k) :
    depth k * (6 * reserve k * (k / threshold k) + 4 * k) ≤
      320 * k * (exponent k + 1) := by
  have hR := (parameters k h).2.2.1
  have hBalance : reserve k * (k / threshold k) ≤ k :=
    (Nat.mul_le_mul_right (k / threshold k) hR).trans
      (by rw [mul_comm]; exact Nat.div_mul_le_self k (threshold k))
  have hCost := Nat.mul_le_mul_left 6 hBalance
  rw [← Nat.mul_assoc] at hCost
  calc
    _ ≤ depth k * (6 * k + 4 * k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hCost _)
    _ = _ := by unfold depth; ring

theorem phase_multiplier (k : ℕ) (h : 2 ≤ exponent k) :
    (1 + 1 / (threshold k : ℝ)) ^ depth k * ((k : ℝ) / (k - reserve k : ℕ)) ≤
      Real.exp (64 / (2 : ℝ) ^ exponent k) := by
  let q := exponent k
  let A := (2 : ℝ) ^ q
  let d := depth k
  let r := reserve k
  let H := threshold k
  have hA : 0 < A := real_level_pos q
  have hk : 0 < k := exponent_nonzero h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hH : (H : ℝ) = (8 : ℝ) ^ q := by simp [H, threshold, q]
  have hHPos : (0 : ℝ) < H := by rw [hH]; positivity
  have hR : (r : ℝ) ≤ 16 * A := by
    change (reserve k : ℝ) ≤ 16 * (2 : ℝ) ^ exponent k
    exact_mod_cast reserve_scale k
  have hD : (d : ℝ) ≤ 32 * A := by
    unfold d depth
    push_cast
    exact mul_le_mul_of_nonneg_left (level_size_le q) (by norm_num)
  have hKR : (4 : ℝ) ^ q ≤ k := by
    have hK : (16 : ℝ) ^ q ≤ k := by exact_mod_cast exponent_base hk
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 16) _).trans hK
  have hHR : (4 : ℝ) ^ q ≤ H := by
    rw [hH]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hInterval : ((16 : ℝ) * A) / (4 : ℝ) ^ q = 16 / A := by
    rw [← pow_two_square q]
    change 16 * A / A ^ 2 = 16 / A
    field_simp
  have hInterval' : ((32 : ℝ) * A) / (4 : ℝ) ^ q = 32 / A := by
    rw [← pow_two_square q]
    change 32 * A / A ^ 2 = 32 / A
    field_simp
  have hRoute : (d : ℝ) / H ≤ 32 / A := calc
    _ ≤ (32 * A) / H := div_le_div_of_nonneg_right hD hHPos.le
    _ ≤ (32 * A) / (4 : ℝ) ^ q := div_le_div_of_nonneg_left (by positivity)
      (by positivity) hHR
    _ = _ := hInterval'
  have hReserve : (r : ℝ) / k ≤ 16 / A := calc
    _ ≤ (16 * A) / k := div_le_div_of_nonneg_right hR hkR.le
    _ ≤ (16 * A) / (4 : ℝ) ^ q := div_le_div_of_nonneg_left (by positivity)
      (by positivity) hKR
    _ = _ := hInterval
  have hHalf : 2 * r ≤ k := (parameters k h).2.2.2
  have hSub : r ≤ k := by omega
  have hPosDiff : (0 : ℝ) < (k - r : ℕ) := by exact_mod_cast (show 0 < k - r by omega)
  have hTwice : (k : ℝ) ≤ 2 * (k - r : ℕ) := by
    rw [Nat.cast_sub hSub]
    have hh : 2 * (r : ℝ) ≤ k := by exact_mod_cast hHalf
    linarith only [hh]
  have hReserve' : (r : ℝ) / (k - r : ℕ) ≤ 32 / A :=
    calc
      _ ≤ 2 * ((r : ℝ) / k) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hPosDiff hkR).mpr
        have ht := mul_le_mul_of_nonneg_left hTwice (Nat.cast_nonneg r)
        linarith only [ht]
      _ ≤ 2 * (16 / A) := mul_le_mul_of_nonneg_left hReserve (by norm_num)
      _ = _ := by ring
  have hParts : (k : ℝ) / (k - r : ℕ) = 1 + (r : ℝ) / (k - r : ℕ) := by
    apply (div_eq_iff hPosDiff.ne').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hPosDiff.ne', Nat.cast_sub hSub]
    ring
  have hExp₁ : (1 + 1 / (H : ℝ)) ^ d ≤ Real.exp ((d : ℝ) / H) := by
    rw [show (d : ℝ) / H = (d : ℝ) * (1 / H) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      simpa only [add_comm] using Real.add_one_le_exp (1 / (H : ℝ))) _
  have hExp₂ : (k : ℝ) / (k - r : ℕ) ≤ Real.exp ((r : ℝ) / (k - r : ℕ)) := by
    rw [hParts, add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ Real.exp ((d : ℝ) / H) * Real.exp ((r : ℝ) / (k - r : ℕ)) :=
      mul_le_mul hExp₁ hExp₂ (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) / H + (r : ℝ) / (k - r : ℕ)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      change (d : ℝ) / H + (r : ℝ) / (k - r : ℕ) ≤ 64 / A
      exact (add_le_add hRoute hReserve').trans_eq (by ring))

end CutEvalTradeoff.Upper.BurntBudget
