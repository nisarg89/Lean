import SantaClaus.Hardness.Rates

/-! Convert bounded approximation factors to the endpoint exponent ε = 1. -/
noncomputable section
namespace SantaClaus.BoundedPower
open Filter


-- uses:
theorem factor {α : ℕ → ℝ} (ha : Factor α) (hb : ∃ c, ∀ n, α n ≤ c) :
    PowerFactor α 1 := by
  obtain ⟨c,hc⟩ := hb
  have hc₁ := (ha 1 (by decide)).trans (hc 1)
  have hc₀ : 0 ≤ lg c := Real.logb_nonneg (by norm_num) hc₁
  refine ⟨1 + lg c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h : lg (α n) ≤ lg c :=
    (Real.logb_le_logb (by norm_num) (zero_lt_one.trans_le (ha n hn))
      (zero_lt_one.trans_le hc₁)).mpr (hc n)
  simp only [sub_self,Real.rpow_zero,mul_one]
  linarith

-- uses: rationalPowerRounding
theorem round : PowerRounding (1 / (4+1)) ∧ PowerRounding (1 / (6+1)) ∧
    PowerRounding (3 / (3+1)) ∧ PowerRounding (1 / 4) := by
  exact ⟨by simpa using rationalPowerRounding (1/(4+1)) (by norm_num),
    by simpa using rationalPowerRounding (1/(6+1)) (by norm_num),
    by simpa using rationalPowerRounding (3/(3+1)) (by norm_num),
    by simpa using rationalPowerRounding (1/4) (by norm_num)⟩

end SantaClaus.BoundedPower
