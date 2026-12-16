import SantaClaus.Hardness.SATLogGrouping

/-! Gap costs at all output sizes in the permitted reduction window. -/
noncomputable section
namespace SantaClaus.SATLogRates
open Filter Topology

-- uses:
theorem double_log {n z C : ℕ} {f : ℝ} (hn : 0 < n) (hC : 0 < C)
    (hC' : 4 * lg C ≤ lg n) (hf : 1 ≤ f) (h : (n : ℝ) ≤ f^2)
    (hl : f ≤ C * lg z) : lg n ≤ 4 * lg (lg z) := by
  have h₀ : 0 < lg z := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith : 0 < f) hl)
    (by positivity : 0 ≤ (C:ℝ))
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith) hl
  rw [Real.logb_pow] at h₁
  rw [Real.logb_mul (by positivity) (by positivity)] at h₂
  norm_num at h₁
  change lg n ≤ 2 * lg f at h₁
  change lg f ≤ lg C + lg (lg z) at h₂
  linarith

-- uses: double_log PowerControl.large
theorem log_charge {α f g : ℕ → ℝ} {p : ℝ} (ha : Factor α) (hp : 0 < p)
    (hb : LogBound α (fun n => lg n / lg (lg n) ^ (p*3)))
    (hf : Tendsto f atTop atTop)
    (hs : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ f n ^ 2 ∧ g n ^ 3 ≤ f n ∧ g n = lg n ^ p)
    (ht : Tendsto (fun n : ℕ => lg n) atTop atTop) : Charge α f g := by
  obtain ⟨A,hA,hα⟩ := hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 hα
  intro C hC
  let T := (4:ℝ)^(p*3)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨1 + C * (1 + A*C*T),by simp only [le_add_iff_nonneg_right]; positivity,?_⟩
  intro K
  filter_upwards [eventually_ge_atTop 1, hf.eventually (eventually_ge_atTop 1), hs,
    hf.eventually (eventually_ge_atTop ((C:ℝ)*N)), ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (4 * lg C))] with n hn hf₁ hh hf₂ h₁ h₂
  intro H z hfH _ hz hH hzH
  have h₃ := double_log hn hC h₂ hf₁ hh.1 (hfH.trans hH)
  have h₄ : 0 < lg (lg z) := by linarith
  have h₅ : 0 < lg z :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by linarith : 0 < H) hH) (by positivity)
  have ha' : 0 < α z := by linarith [ha z hz]
  let q := lg (lg z) ^ (p*3)
  have hq : 0 < q := by unfold q; positivity
  have hg : g n ^ 3 ≤ T*q := by
    have he : g n ^ 3 = lg n ^ (p*3) := by
      rw [hh.2.2]
      simpa using (Real.rpow_mul_natCast (by linarith : 0 ≤ lg n) p 3).symm
    rw [he]
    apply (Real.rpow_le_rpow (by linarith : 0 ≤ lg n) h₃ (by positivity : 0 ≤ p*3)).trans_eq
    exact Real.mul_rpow (by norm_num) h₄.le
  have hα' : lg (2 * α z) ≤ 1 + A * (lg z / q) := by
    have hm : lg (2 * α z) = 1 + lg (α z) := by
      change Real.logb 2 (2 * α z) = _
      rw [Real.logb_mul (by norm_num) ha'.ne', Real.logb_self_eq_one (by norm_num)]
      rfl
    rw [hm]
    exact add_le_add_right (hN z (PowerControl.large hC hz (hf₂.trans hfH) hH)) _
  have hg' : 0 ≤ g n := by rw [hh.2.2]; positivity
  have h₆ : A * (lg z / q) * g n ^ 3 ≤ A*C*T*H := by
    calc
      _ ≤ A * (lg z / q) * (T*q) := by gcongr
      _ = A * T * lg z := by field_simp
      _ ≤ A * T * ((C:ℝ) * H) := by gcongr
      _ = _ := by ring
  have h₇ : lg (2 * α z) * g n ^ 3 ≤ (1 + A*C*T)*H := by
    apply (mul_le_mul_of_nonneg_right hα' (pow_nonneg hg' 3)).trans
    rw [add_mul,one_mul,add_mul,one_mul]
    exact add_le_add (hh.2.1.trans hfH) h₆
  rw [mul_assoc,add_mul,one_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₇ (by positivity : 0 ≤ (C:ℝ))).trans
    (le_add_of_nonneg_left (by linarith))

-- uses: PowerControl.large
theorem poly_charge {α f g : ℕ → ℝ} (ha : Polylog α)
    (hf : Tendsto f atTop atTop)
    (hs : ∀ᶠ n : ℕ in atTop, f n ≤ n ∧ lg n * g n ^ 3 = f n)
    (ht : Tendsto (fun n : ℕ => lg n) atTop atTop) : Charge α f g := by
  obtain ⟨ha',A,d,hA,hα⟩ := ha
  intro C hC
  let T := 1 + |lg A| + 2*d
  have hT : 0 < T := by unfold T; positivity
  refine ⟨1+C*T,by simp only [le_add_iff_nonneg_right]; positivity,?_⟩
  intro K
  filter_upwards [eventually_ge_atTop (C*K), hf.eventually (eventually_ge_atTop ((C:ℝ)*(2:ℕ))),
    hs, ht.eventually (eventually_ge_atTop 1)] with n hn hf₁ hh h₁
  intro H z hfH hH hz hH' hzH
  have hz' : 2 ≤ z := PowerControl.large hC hz (hf₁.trans hfH) hH'
  have h₀ : 0 < H := lt_of_lt_of_le (by positivity : 0 < (C:ℝ)*(2:ℕ)) (hf₁.trans hfH)
  have hl : 0 < lg z := pos_of_mul_pos_right (h₀.trans_le hH') (by positivity)
  have hz₂ : lg z ≤ (n:ℝ)^2 := by
    have hn' : (C:ℝ)*K ≤ n := by exact_mod_cast hn
    calc
      _ ≤ C * H := hzH
      _ ≤ C * ((K:ℝ)*n) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact hH.trans (mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg _))
      _ ≤ _ := by rw [← mul_assoc,pow_two]; gcongr
  have hz₃ : lg (lg z) ≤ 2 * lg n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hl hz₂
    rw [Real.logb_pow] at h
    norm_num at h
    exact h
  have ha₁ : 0 < α z := by linarith [ha' z hz]
  have hb : lg (2 * α z) ≤ T * lg n := by
    have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) ha₁ (hα z hz')
    rw [Real.logb_mul hA.ne' (by positivity), Real.logb_pow] at h₂
    change lg (α z) ≤ lg A + d * lg (lg z) at h₂
    have hm : lg (2 * α z) = 1 + lg (α z) := by
      change Real.logb 2 (2 * α z) = _
      rw [Real.logb_mul (by norm_num) ha₁.ne', Real.logb_self_eq_one (by norm_num)]
      rfl
    have h₃ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (lg A))
    have h₄ := mul_le_mul_of_nonneg_left hz₃ (Nat.cast_nonneg d)
    unfold T
    linarith [le_abs_self (lg A)]
  have h₅ : 0 < g n ^ 3 := pos_of_mul_pos_right
    (show 0 < lg n * g n ^ 3 by rw [hh.2]; exact lt_of_lt_of_le (by positivity) hf₁)
    (by linarith)
  calc
    _ ≤ C * (T * lg n) * g n ^ 3 := by gcongr
    _ = (C:ℝ) * T * f n := by rw [← hh.2]; ring
    _ ≤ (C:ℝ) * T * H := by gcongr
    _ ≤ _ := by rw [add_mul,one_mul]; exact le_add_of_nonneg_left h₀.le

end SantaClaus.SATLogRates
