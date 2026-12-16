import SantaClaus.Hardness.SATLogGrouping

/-! A common comparison with a fractional power and the integer logarithm ceiling. -/
noncomputable section
namespace SantaClaus.SATLogRates
open Filter Topology

-- uses:
theorem logarithm_nonneg (n : ℕ) : 0 ≤ lg n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [lg]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

-- uses:
theorem logarithm_tends : Tendsto (fun n : ℕ => lg n) atTop atTop := by
  exact (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    tendsto_natCast_atTop_atTop

-- uses:
theorem slow (p δ A : ℝ) (hδ : 0 < δ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * lg n ^ p ≤ (n : ℝ)^δ := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop p hδ).def
    (show 0 < (Real.log 2)^p / A by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n h' hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  change ‖Real.log n ^ p‖ ≤ Real.log 2 ^ p / A * ‖(n:ℝ)^δ‖ at h'
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ Real.log n ^ p),
    Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^δ), div_mul_eq_mul_div,
    le_div_iff₀ hA] at h'
  rw [lg, Real.div_rpow hl h₂.le, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

-- uses: slow
theorem half : ∀ᶠ n : ℕ in atTop, lg n ≤ (n : ℝ)^(1/2 : ℝ) := by
  simpa using slow 1 (1/2) 1 (by norm_num) (by norm_num)

-- uses: roundsLog_bounds
theorem ceiling {n : ℕ} (hn : 0 < n) (hl : 1 ≤ lg n) :
    1 ≤ roundsLog n ∧ lg n ≤ (roundsLog n : ℝ) ∧ (roundsLog n : ℝ) ≤ 4 * lg n := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := roundsLog_bounds hn
  have he : lg (2 * n) = 1 + lg n := by
    change Real.logb 2 (2 * n) = _
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    rfl
  rw [he] at h₁ h₂
  exact ⟨h₃, by linarith, by linarith⟩

-- uses: half logarithm_nonneg
theorem subpower : ∀ᶠ n : ℕ in atTop,
    (n : ℝ)^(3/4 : ℝ) * lg n^(1/4 : ℝ) ≤ (n : ℝ)^(7/8 : ℝ) := by
  filter_upwards [half,eventually_ge_atTop 1] with n h hn
  have hn' : 0 < (n : ℝ) := by positivity
  calc
    _ ≤ (n : ℝ)^(3/4 : ℝ) * ((n : ℝ)^(1/2 : ℝ))^(1/4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (logarithm_nonneg n) h (by norm_num))
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
      norm_num

end SantaClaus.SATLogRates
