import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace BalancedFairDivision.Addendum.CommonLowerConstants

private theorem eight_mul_le_two_pow (n : ℕ) (hn : 6 ≤ n) :
    8 * (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ, pow_succ]
    linarith

private theorem log_half_le {success bound : ℝ} (hsuccess : 7 / 12 ≤ success)
    (hcap : success ≤ bound) : -Real.log 2 ≤ Real.log bound := by
  have hhalf := (by norm_num : (1 : ℝ) / 2 ≤ 7 / 12).trans (hsuccess.trans hcap)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hhalf
  rwa [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlog

private theorem logged_core_cap {n T : ℕ} {a success : ℝ}
    (hrad : 0 < 2 * (n : ℝ) * a) (ha1 : 0 < a + 1) (hsuccess : 7 / 12 ≤ success)
    (hcap : success ≤ (2 : ℝ) ^ T * Real.sqrt (2 * n * a) /
      (a + 1) ^ ((n : ℝ) / 2)) :
    -Real.log 2 ≤ (T : ℝ) * Real.log 2 + Real.log (2 * n * a) / 2 -
      (n : ℝ) / 2 * Real.log (a + 1) := by
  have hlog := log_half_le hsuccess hcap
  rwa [Real.log_div (by positivity) (Real.rpow_pos_of_pos ha1 _).ne',
    Real.log_mul (by positivity) (Real.sqrt_pos.2 hrad).ne', Real.log_pow,
    Real.log_sqrt hrad.le, Real.log_rpow ha1] at hlog

private theorem three_log_two_le_two_log {base : ℝ} (hbase : 3 ≤ base) :
    3 * Real.log 2 ≤ 2 * Real.log base := by
  have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ base ^ (2 : ℕ) := by nlinarith [sq_nonneg (base - 3)]
  have hlogs := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (3 : ℕ)) hpow
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlogs

private theorem log_query_upper {a q : ℝ} (ha : 2 ≤ a) (hq : 0 < q) (hqa : q ≤ a + 2) :
    Real.log q ≤ 2 * Real.log (a + 1) := by
  have hpow : q ≤ (a + 1) ^ (2 : ℕ) := hqa.trans (by nlinarith [sq_nonneg (a - 2)])
  have hlogs := Real.log_le_log hq hpow
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlogs

theorem uniform_lower_bound {n T : ℕ} {a q success : ℝ} (hn : 6 ≤ n)
    (ha : 2 ≤ a) (hq : 0 < q) (hqa : q ≤ a + 2)
    (hsuccess : 7 / 12 ≤ success)
    (hcap : success ≤ (2 : ℝ) ^ T * Real.sqrt (2 * n * a) /
      (a + 1) ^ ((n : ℝ) / 2)) :
    (n : ℝ) * Real.logb 2 q / 24 ≤ T := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : 0 < a + 1 := by linarith
  have hrad : 0 < 2 * (n : ℝ) * a := by positivity
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscaled : 4 * (2 * (n : ℝ) * a) ≤ (2 : ℝ) ^ n * (a + 1) := by
    calc
      4 * (2 * (n : ℝ) * a) = (8 * (n : ℝ)) * a := by ring
      _ ≤ (2 : ℝ) ^ n * a := mul_le_mul_of_nonneg_right (eight_mul_le_two_pow n hn) (by linarith)
      _ ≤ (2 : ℝ) ^ n * (a + 1) := by gcongr; linarith
  have hlogRad := Real.log_le_log (show 0 < 4 * (2 * (n : ℝ) * a) by positivity) hscaled
  rw [Real.log_mul (by norm_num) hrad.ne', Real.log_mul (by positivity) ha1.ne',
    Real.log_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hlogRad
  simp only [Nat.cast_ofNat] at hlogRad
  have hlogCap := logged_core_cap hrad ha1 hsuccess hcap
  have hlogBase := three_log_two_le_two_log (show 3 ≤ a + 1 by linarith)
  have hlogA : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
  have hlogQ := log_query_upper ha hq hqa
  rw [← Real.log_div_log]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).2
  rw [← mul_div_assoc]
  apply (div_le_iff₀ htwo).2
  nlinarith only [hlogRad, hlogCap, mul_nonneg (sub_nonneg.mpr hnR) hlogA,
    mul_le_mul_of_nonneg_left hlogBase (show (0 : ℝ) ≤ n by positivity),
    mul_le_mul_of_nonneg_left hlogQ (show (0 : ℝ) ≤ n by positivity)]

theorem small_n_lower_bound {n T : ℕ} {a q success : ℝ} (hn : 2 ≤ n) (hn6 : n < 6)
    (ha : 2 ≤ a) (hq : 0 < q) (hqa : q ≤ a + 2)
    (hsuccess : 7 / 12 ≤ success)
    (hcap : success ≤ (2 : ℝ) ^ T * Real.sqrt (2 * n * a) /
      (a + 1) ^ ((n : ℝ) / 2)) :
    (n : ℝ) * Real.logb 2 q / 8 - 3 ≤ T := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn5 : (n : ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
  have ha1 : 0 < a + 1 := by linarith
  have hrad : 0 < 2 * (n : ℝ) * a := by positivity
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscaled : 2 * (n : ℝ) * a ≤ (2 : ℝ) ^ (4 : ℕ) * (a + 1) := by
    calc
      _ ≤ 16 * a := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := by norm_num
  have hlogRad := Real.log_le_log hrad hscaled
  rw [Real.log_mul (by positivity) ha1.ne', Real.log_pow, Nat.cast_ofNat] at hlogRad
  have hlogCap := logged_core_cap hrad ha1 hsuccess hcap
  have hlogA : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
  have hlogQ := log_query_upper ha hq hqa
  rw [← Real.log_div_log]
  apply (sub_le_iff_le_add).2
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).2
  rw [← mul_div_assoc]
  apply (div_le_iff₀ htwo).2
  nlinarith only [hlogRad, hlogCap, mul_nonneg (sub_nonneg.mpr hnR) hlogA,
    mul_le_mul_of_nonneg_left hlogQ (show (0 : ℝ) ≤ n by positivity)]

theorem sparse_pair_lower_bound {m b T : ℕ} {success : ℝ} (hm : 0 < m) (hb : 4 * b ≤ m)
    (hsuccess : 7 / 12 ≤ success) (hcap : success ≤ ((T : ℝ) + 2 * b) / m) :
    (m : ℝ) / 12 ≤ T := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbR : 4 * (b : ℝ) ≤ m := by exact_mod_cast hb
  have h := (le_div_iff₀ hmR).1 (hsuccess.trans hcap)
  linarith

private theorem central_binom_ge_three_pow (b : ℕ) (hb : 1 ≤ b) :
    (3 : ℝ) ^ b * 2 ≤ 3 * (b.centralBinom : ℝ) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [Nat.centralBinom, Nat.choose]
  | succ b hb ih =>
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hrec : ((b : ℝ) + 1) * ((b + 1).centralBinom : ℝ) =
        2 * (2 * (b : ℝ) + 1) * (b.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ b
    have hstep : 3 * (b.centralBinom : ℝ) ≤ ((b + 1).centralBinom : ℝ) := by
      apply (mul_le_mul_iff_right₀ (show 0 < (b : ℝ) + 1 by positivity)).mp
      nlinarith only [hrec, mul_nonneg (sub_nonneg.mpr hbR) (Nat.cast_nonneg b.centralBinom :
        0 ≤ (b.centralBinom : ℝ))]
    calc
      (3 : ℝ) ^ (b + 1) * 2 = 3 * (3 ^ b * 2) := by rw [pow_succ]; ring
      _ ≤ 3 * (3 * (b.centralBinom : ℝ)) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ 3 * ((b + 1).centralBinom : ℝ) := mul_le_mul_of_nonneg_left hstep (by norm_num)

theorem dense_pair_lower_bound {m b T : ℕ} {success : ℝ} (hmb : 2 * b ≤ m) (hb : m < 4 * b)
    (hsuccess : 7 / 12 ≤ success)
    (hcap : success ≤ (2 : ℝ) ^ T * ((2 : ℝ) ^ b / (m.choose b : ℝ))) :
    (m : ℝ) / 8 - 3 / 2 ≤ T := by
  have hb1 : 1 ≤ b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hmR : (m : ℝ) ≤ 4 * (b : ℝ) := by exact_mod_cast hb.le
  have hchoose : 0 < (m.choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (show b ≤ m by omega)
  have hcentral : (b.centralBinom : ℝ) ≤ (m.choose b : ℝ) := by
    exact_mod_cast (show b.centralBinom ≤ m.choose b from Nat.choose_le_choose b hmb)
  have hchooseLower := (central_binom_ge_three_pow b hb1).trans
    (mul_le_mul_of_nonneg_left hcentral (by norm_num : (0 : ℝ) ≤ 3))
  have hlogChoose := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ b * 2) hchooseLower
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow,
    Real.log_mul (by norm_num) hchoose.ne'] at hlogChoose
  have hlogCap := log_half_le hsuccess hcap
  rw [← mul_div_assoc, Real.log_div (by positivity) hchoose.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlogCap
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 := three_log_two_le_two_log (show (3 : ℝ) ≤ 3 by rfl)
  apply (mul_le_mul_iff_right₀ htwo).mp
  nlinarith only [hlogChoose, hlogCap,
    mul_le_mul_of_nonneg_left hlog3 (sub_nonneg.mpr hbR),
    mul_nonneg (sub_nonneg.mpr hmR) htwo.le]


end BalancedFairDivision.Addendum.CommonLowerConstants
