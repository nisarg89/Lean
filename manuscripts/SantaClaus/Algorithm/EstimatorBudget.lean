import SantaClaus.Algorithm.Rates

/-! Global budget for the tree estimator with no dependence on the number of free goods. -/
noncomputable section
namespace SantaClaus

theorem estimator_value_budget {n : ℕ} (hn : 0 < n) (h : ℕ) :
    4 * (n : ℝ) * Real.exp (-(lossSC n h : ℝ) / 320) < 1/8 := by
  obtain ⟨-, -, -, hℓ, hpow⟩ := roundsLog_bounds hn
  have hG : 320 * (roundsLog n + 6) ≤ lossSC n h := by
    refine le_trans ?_ (loss_reserve n h 1 (by omega))
    unfold congestionSC
    norm_num
    omega
  have hG' : 320 * ((roundsLog n : ℝ) + 6) ≤ lossSC n h := by exact_mod_cast hG
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc : (2 : ℝ)^(roundsLog n + 6) ≤ Real.exp ((lossSC n h : ℝ) / 320) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (roundsLog n : ℝ) + 6 by positivity)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow' : 2 * (n : ℝ) ≤ 2 ^ roundsLog n := by exact_mod_cast hpow
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  rw [pow_add] at hc
  linarith

theorem estimator_load_budget {n : ℕ} (hn : 0 < n) (h : ℕ) :
    (1/8 : ℝ) + (2^(roundsLog n + 1) + 128 * (n : ℝ) * 2^(h+1)) /
      2^(congestionSC n h / 16) < 1 := by
  have hpow := (roundsLog_bounds hn).2.2.2.2
  have hk : roundsLog n + h + 11 ≤ congestionSC n h / 16 := by unfold congestionSC; omega
  have he : 2^(roundsLog n + h + 11) ≤ 2^(congestionSC n h / 16) :=
    Nat.pow_le_pow_right (by decide) hk
  have h₂ : 2 * (2^(roundsLog n + 1) + 128 * n * 2^(h+1)) ≤
      2^(congestionSC n h/16) := by
    refine le_trans ?_ he
    rw [pow_add, pow_add, pow_add, pow_add]
    have h₁ : 1 ≤ 2^h := one_le_pow₀ (by decide)
    nlinarith [Nat.mul_le_mul_left (2^roundsLog n) h₁, Nat.mul_le_mul_right (2^h) hpow]
  have h₂' : 2 * (2^(roundsLog n + 1) + 128 * (n : ℝ) * 2^(h+1)) ≤
      2^(congestionSC n h/16) := by exact_mod_cast h₂
  have ht : (2^(roundsLog n + 1) + 128 * (n : ℝ) * 2^(h+1)) /
      2^(congestionSC n h / 16) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith

theorem load_exceeds_marker (n h : ℕ) {v : ℝ}
    (hv : (congestionSC n h : ℝ) < v) :
    (2 : ℝ)^(congestionSC n h / 16) ≤ (2 : ℝ)^(v/16) := by
  have h : ((↑(congestionSC n h / 16) : ℝ) * 16) ≤ congestionSC n h := by
    exact_mod_cast Nat.div_mul_le_self (congestionSC n h) 16
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end SantaClaus
