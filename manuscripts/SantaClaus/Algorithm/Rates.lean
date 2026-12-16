import SantaClaus.Algorithm.Parameters

/-! Explicit constants in the accuracy and depth bounds of Theorem 1. -/
noncomputable section
namespace SantaClaus

theorem fixed_accuracy_rates {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    1 ≤ ⌈1 / ε⌉₊ ∧ (⌈1 / ε⌉₊ : ℝ) ≤ 2 / ε ∧
    (n : ℝ) ^ (1 / (⌈1 / ε⌉₊ : ℝ)) + lg n ^ 3 ≤
      217 * (1 / ε)^3 * (n : ℝ)^ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ 1 / ε := (le_div_iff₀ hε).2 (by simpa using h₁)
  have hc := Nat.le_ceil (1 / ε)
  have hb : 1 ≤ ⌈1 / ε⌉₊ := by exact_mod_cast hL.trans hc
  refine ⟨hb, ?_, ?_⟩
  · have hc' := Nat.ceil_lt_add_one (show 0 ≤ 1 / ε by positivity)
    rw [show 2 / ε = 1 / ε + 1 / ε by ring]
    linarith
  have hpow : (n : ℝ) ^ (1 / (⌈1 / ε⌉₊ : ℝ)) ≤ (n : ℝ)^ε := by
    apply Real.rpow_le_rpow_of_exponent_le hn'
    apply (div_le_iff₀ (show (0 : ℝ) < ⌈1 / ε⌉₊ from by exact_mod_cast hb)).2
    rw [mul_comm]
    exact (div_le_iff₀ hε).1 hc
  have hpow' : (n : ℝ)^ε ≤ (1 / ε)^3 * (n : ℝ)^ε := by
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL)
  have hlog₀ := Real.log_natCast_nonneg n
  have hlog₂ : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : lg n ≤ 6 * (1 / ε) * (n : ℝ)^(ε / 3) := by
    calc
      lg n ≤ Real.log n / (1 / 2) := div_le_div_of_nonneg_left hlog₀ (by norm_num) hlog₂
      _ ≤ ((n : ℝ)^(ε / 3) / (ε / 3)) / (1 / 2) :=
        div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div n (by positivity)) (by norm_num)
      _ = _ := by ring
  have hcube := pow_le_pow_left₀ (show 0 ≤ lg n from div_nonneg hlog₀ (by linarith)) hlog 3
  have he : ((n : ℝ)^(ε / 3))^3 = (n : ℝ)^ε := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [mul_pow, he] at hcube
  linarith

theorem roundsLog_bounds {n : ℕ} (hn : 0 < n) :
    1 ≤ lg (2 * n) ∧ lg (2 * n) ≤ (roundsLog n : ℝ) ∧
    (roundsLog n : ℝ) ≤ 2 * lg (2 * n) ∧ 0 < roundsLog n ∧
    2 * n ≤ 2 ^ roundsLog n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1 ≤ lg (2 * n) := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  refine ⟨h₁, Nat.le_ceil _, ?_, ?_, ?_⟩
  · unfold roundsLog
    linarith [Nat.ceil_lt_add_one (show 0 ≤ lg (2 * n) by linarith)]
  · rw [roundsLog_eq]
    exact Nat.clog_pos (by decide) (by omega)
  · rw [roundsLog_eq]
    exact Nat.le_pow_clog (by decide) _

theorem loss_factor {n b : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) :
    2 * (lossSC n (min b (roundsLog n)) : ℝ) ≤
      2^40 * ((n : ℝ) ^ (1 / (b : ℝ)) + lg n ^ 3) := by
  let h := min b (roundsLog n)
  let x := (n : ℝ) ^ (1 / (b : ℝ))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ x := Real.one_le_rpow (by linarith) (by positivity)
  have hℓ : 0 < roundsLog n := by
    rw [roundsLog_eq]
    exact Nat.clog_pos (by decide) (by omega)
  have hr : (⌈(n : ℝ) ^ (1 / (h : ℝ))⌉₊ : ℝ) ≤ 2 * x := by
    by_cases hb' : b ≤ roundsLog n
    · rw [show h = b by exact min_eq_left hb']
      change (⌈x⌉₊ : ℝ) ≤ 2 * x
      linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
    · have h₂ : ⌈(n : ℝ) ^ (1 / (h : ℝ))⌉₊ ≤ 2 := by
        rw [show h = roundsLog n by exact min_eq_right (by omega)]
        apply (depth_root_le_iff _ _ _ hℓ).2
        rw [roundsLog_eq]
        exact le_trans (by omega) (Nat.le_pow_clog (by decide) (2*n))
      have : (⌈(n : ℝ) ^ (1 / (h : ℝ))⌉₊ : ℝ) ≤ 2 := by exact_mod_cast h₂
      linarith
  have hlog : 1 ≤ lg n := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn'
  have hlog' : lg (2*n) = 1 + lg n := by
    change Real.logb 2 _ = 1 + Real.logb 2 _
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have hL : (roundsLog n : ℝ) ≤ 3 * lg n := by
    unfold roundsLog
    linarith [Nat.ceil_lt_add_one (show 0 ≤ lg (2*n) by linarith)]
  have hh : (h : ℝ) ≤ roundsLog n := by exact_mod_cast min_le_right b (roundsLog n)
  have hk : (congestionSC n h : ℝ) ≤ 10000 * lg n := by
    unfold congestionSC
    push_cast
    linarith
  have hl : (0 : ℝ) ≤ lg n := by linarith
  have hm : (congestionSC n h : ℝ) * (4 * (roundsLog n : ℝ))^2 ≤
      10000 * lg n * (4 * (3 * lg n))^2 := by gcongr
  change 2 * (lossSC n h : ℝ) ≤ 2^40 * (x + lg n ^ 3)
  unfold lossSC
  push_cast
  rw [mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num)]
  apply max_le <;> linarith [show 0 ≤ lg n ^ 3 by positivity]

end SantaClaus
