import FairDivision.Cake.Probability.GridMoments

/-! Cubic grid budgets with the paper’s scale and constants. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.GridBudget

open MeasureTheory Set
open scoped BigOperators ENNReal

private theorem grid_scale_bound (k g : ℕ) (hg : 0 < g) (hk : 2 * g ≤ k) :
    (k : ℝ≥0∞)^3 * (k / g : ℕ) * ((Nat.choose (k / g + 2) 3 : ℕ) : ℝ≥0∞)⁻¹ ≤
      24 * (g : ℝ≥0∞)^2 * k := by
  let b := k / g
  have hb : 2 ≤ b := (Nat.le_div_iff_mul_le hg).mpr hk
  have hc : 0 < (b + 2).choose 3 := Nat.choose_pos (by omega)
  have hkn : k ≤ 2 * g * b := by
    have hmod := Nat.mod_lt k hg
    have hdiv := Nat.mod_add_div k g
    change k % g + g * b = k at hdiv
    have hgb := Nat.mul_le_mul_left g (show 1 ≤ b by omega)
    rw [Nat.mul_one] at hgb
    rw [show 2 * g * b = g * b + g * b by ring]
    omega
  have hchoose : 6 * (b + 2).choose 3 = b * (b + 1) * (b + 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (b + 2) 3
    rw [show (3 : ℕ) = 2 + 1 by decide, Nat.descFactorial_succ,
      show (2 : ℕ) = 1 + 1 by decide, Nat.descFactorial_succ, Nat.descFactorial_one] at h
    simpa [Nat.factorial, Nat.add_sub_cancel, Nat.mul_assoc,
      show b + 2 - 1 = b + 1 by omega] using h.symm
  have ha : ((b + 2).choose 3 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  change (k : ℝ≥0∞)^3 * (b : ℕ) * ((Nat.choose (b + 2) 3 : ℕ) : ℝ≥0∞)⁻¹ ≤ _
  apply (ENNReal.toReal_le_toReal
    (by simp [ENNReal.mul_ne_top, ENNReal.inv_ne_top.mpr ha])
    (by simp [ENNReal.mul_ne_top])).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  have hcR : 0 < ((b + 2).choose 3 : ℝ) := by exact_mod_cast hc
  rw [← div_eq_mul_inv, div_le_iff₀ hcR]
  have hbR : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hknR : (k : ℝ) ≤ 2 * (g : ℝ) * (b : ℝ) := by exact_mod_cast hkn
  have hcc : 6 * ((b + 2).choose 3 : ℝ) = (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) := by
    exact_mod_cast hchoose
  have hsq : (k : ℝ)^2 ≤ (2 * (g : ℝ) * (b : ℝ))^2 := by gcongr
  have hscale : (k : ℝ)^3 * (b : ℝ) ≤ 4 * (g : ℝ)^2 * k * (b : ℝ)^3 := by
    calc
      (k : ℝ)^3 * (b : ℝ) = (k : ℝ)^2 * (k * (b : ℝ)) := by ring
      _ ≤ (2 * (g : ℝ) * (b : ℝ))^2 * (k * (b : ℝ)) := by gcongr
      _ = 4 * (g : ℝ)^2 * k * (b : ℝ)^3 := by ring
  have hb3 : (b : ℝ)^3 ≤ (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) := by
    calc
      (b : ℝ)^3 = (b : ℝ) * b * b := by ring
      _ ≤ _ := by gcongr <;> linarith
  calc
    (k : ℝ)^3 * (b : ℝ) ≤ 4 * (g : ℝ)^2 * k * (b : ℝ)^3 := hscale
    _ ≤ 4 * (g : ℝ)^2 * k * ((b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2)) := by gcongr
    _ = 24 * (g : ℝ)^2 * k * ((b + 2).choose 3 : ℝ) := by rw [← hcc]; ring

private theorem one_add_cube_le (a : ℝ≥0∞) : (1 + a)^3 ≤ 4 * (1 + a^3) := by
  by_cases ha : a = ∞
  · simp [ha]
  have hl : (1 + a)^3 ≠ ∞ := ENNReal.pow_ne_top (by simp [ha])
  have hr : 4 * (1 + a^3) ≠ ∞ := ENNReal.mul_ne_top (by simp)
    (by simp [ENNReal.pow_ne_top ha])
  apply (ENNReal.toReal_le_toReal hl hr).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) ha,
    ENNReal.toReal_add (by simp) (ENNReal.pow_ne_top ha), ENNReal.toReal_pow]
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
  nlinarith [mul_nonneg (show 0 ≤ 1 + a.toReal by positivity) (sq_nonneg (a.toReal - 1))]

/-- The two grid cost bounds with the manuscript's constants. -/
theorem grid_budget_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k g : ℕ) (hg : 0 < g) (hk : 2 * g ≤ k)
    (mass : Fin (k / g) → Ω → ℝ≥0∞) (hm : ∀ j, Measurable (mass j))
    (hexact : ∀ j, (∫⁻ ω, (mass j ω)^3 ∂μ) =
      ((Nat.choose (k / g + 2) 3 : ℕ) : ℝ≥0∞)⁻¹) :
    ((k : ℝ≥0∞)^3 * ∑ j, ∫⁻ ω, (mass j ω)^3 ∂μ) ≤ 24 * (g : ℝ≥0∞)^2 * k ∧
    (∫⁻ ω, ∑ j, (1 + (k : ℝ≥0∞) * mass j ω)^3 ∂μ) ≤ 100 * (g : ℝ≥0∞)^2 * k := by
  have hscale : ((k : ℝ≥0∞)^3 * ∑ j, ∫⁻ ω, (mass j ω)^3 ∂μ) ≤ 24 * (g : ℝ≥0∞)^2 * k := by
    simp_rw [hexact]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using grid_scale_bound k g hg hk
  refine ⟨hscale, ?_⟩
  have hgk : (k / g : ℕ) ≤ g ^ 2 * k :=
    (Nat.div_le_self _ _).trans (by
      simpa using Nat.mul_le_mul_right k (Nat.succ_le_of_lt (pow_pos hg 2)))
  have hgkE : (k / g : ℕ) ≤ (g : ℝ≥0∞)^2 * k := by exact_mod_cast hgk
  calc
    _ ≤ ∫⁻ ω, ∑ j, 4 * (1 + ((k : ℝ≥0∞) * mass j ω)^3) ∂μ :=
      lintegral_mono fun ω => Finset.sum_le_sum fun j _ => one_add_cube_le _
    _ = 4 * ((k / g : ℕ) + ((k : ℝ≥0∞)^3 * ∑ j, ∫⁻ ω, (mass j ω)^3 ∂μ)) := by
      simp_rw [mul_pow, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hp (j : Fin (k / g)) : Measurable (fun ω => (mass j ω)^3) :=
        (hm j).pow_const 3
      rw [lintegral_const_mul' 4
          (fun ω : Ω => (k / g : ℕ) + (k : ℝ≥0∞)^3 * ∑ j, (mass j ω)^3) (by simp),
        lintegral_add_left (f := fun _ : Ω => ((k / g : ℕ) : ℝ≥0∞)) measurable_const,
        lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' ((k : ℝ≥0∞)^3) (fun ω => ∑ j, (mass j ω)^3) (by simp),
        lintegral_finsetSum _ (f := fun j ω => (mass j ω)^3) (fun j _ => hp j)]
    _ ≤ 4 * ((g : ℝ≥0∞)^2 * k + 24 * (g : ℝ≥0∞)^2 * k) := by gcongr
    _ = 100 * (g : ℝ≥0∞)^2 * k := by ring

end RandomizedProportionalCake.Upper.GridBudget
