import SantaClaus.Algorithm.Threshold

/-! The polynomial-time rational comparison and the two numerical regimes of the promise test. -/
noncomputable section
namespace SantaClaus

def gapCutoff (C b : ℕ) : ℕ := (C * (2*b)^3)^(2*b)

theorem gap_large_factor {C n b : ℕ} (hb : 0 < b) (hn : 0 < n)
    (h : gapCutoff C b ≤ n) :
    (C : ℝ) * (2 * (b : ℝ))^3 * (n : ℝ)^(1 / (2 * (b : ℝ))) ≤
      (n : ℝ)^(1 / (b : ℝ)) := by
  let B := 2*b
  have hp : (0 : ℝ) < B := by unfold B; positivity
  have h₁ : (C : ℝ) * (2 * (b : ℝ))^3 ≤ (n : ℝ)^(1 / (2 * (b : ℝ))) := by
    rw [show 2 * (b : ℝ) = (B : ℝ) by unfold B; push_cast; rfl]
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hp,
      Real.rpow_natCast]
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  congr 1
  ring

theorem gap_power_test {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {z : ℚ} (hz : 0 ≤ z) :
    (1 ≤ (n : ℚ) * z^b) ↔ (n : ℝ)^(-(1 / (b : ℝ))) ≤ z := by
  have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
  rw [show -(1 / (b : ℝ)) = (-1 : ℝ) * (b : ℝ)⁻¹ by ring,
    Real.rpow_mul (by positivity), Real.rpow_neg_one,
    Real.rpow_inv_le_iff_of_pos (by positivity) hz' (by positivity),
    Real.rpow_natCast, inv_le_iff_one_le_mul₀' (by positivity)]
  norm_cast

theorem gap_bernoulli {n b : ℕ} (hn : 2 ≤ n) (hb : 0 < b) :
    (n : ℝ)^(-(1 / (b : ℝ))) ≤ 1 - 1 / (2 * (b : ℝ)) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : 1 / (2 * (b : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  have h₀ : (0 : ℝ) ≤ 1 - 1 / (2 * (b : ℝ)) := sub_nonneg.mpr hδ
  rw [show -(1 / (b : ℝ)) = (-1 : ℝ) * (b : ℝ)⁻¹ by ring,
    Real.rpow_mul (by positivity), Real.rpow_neg_one,
    Real.rpow_inv_le_iff_of_pos (by positivity) h₀ (by positivity),
    Real.rpow_natCast]
  calc
    _ ≤ (2 : ℝ)⁻¹ := by gcongr
    _ = 1 + (b : ℝ) * -(1 / (2 * (b : ℝ))) := by field_simp; ring
    _ ≤ _ := by
      rw [sub_eq_add_neg]
      exact one_add_mul_le_pow (by linarith) b

def roundedUnits (D : ℕ) (x : ℚ) : ℕ := min D ⌊D * x⌋₊

theorem roundedUnits_upper {D m : ℕ} (x : Fin m → ℚ) (hx : ∀ g, 0 ≤ x g) :
    ((∑ g, roundedUnits D (x g) : ℕ) : ℚ) ≤ (D : ℚ) * ∑ g, x g := by
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  unfold roundedUnits
  exact le_trans (Nat.cast_le.mpr (min_le_right _ _))
    (Nat.floor_le (mul_nonneg (by positivity) (hx g)))

theorem roundedUnits_lower {D m : ℕ} (x : Fin m → ℚ) (hx : 1 ≤ ∑ g, x g) :
    D ≤ (∑ g, roundedUnits D (x g)) + m := by
  by_contra! h
  have hi (g : Fin m) : roundedUnits D (x g) < D :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun j => roundedUnits D (x j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)) (by omega)
  have he (g : Fin m) : (D : ℚ) * x g ≤ (roundedUnits D (x g) : ℚ) + 1 := by
    have hf : ⌊(D : ℚ) * x g⌋₊ ≤ D := by
      have := hi g
      unfold roundedUnits at this
      omega
    rw [roundedUnits, min_eq_right hf]
    exact (Nat.lt_floor_add_one _).le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun g _ => he g)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hc : (D : ℚ) ≤ ↑(∑ g, roundedUnits D (x g)) + (m : ℚ) := by
    rw [Nat.cast_sum]
    exact (le_mul_of_one_le_right (by positivity) hx).trans hs
  exact h.not_ge (by exact_mod_cast hc)

end SantaClaus
