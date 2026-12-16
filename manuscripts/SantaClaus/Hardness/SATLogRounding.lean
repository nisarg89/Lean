import SantaClaus.Hardness.SATLogGrowth

/-! The integer group approximations and the exact real-valued balances they approximate. -/
noncomputable section
namespace SantaClaus.SATLogRates
open Filter Topology

-- uses: ceiling logarithm_tends
theorem accurate_log {p : ℝ} (hp : 0 < p) :
    Accurate (fun n : ℕ => lg n ^ p) roundsLog p := by
  have h₀ : 1 ≤ (4:ℝ)^p := Real.one_le_rpow (by norm_num) hp.le
  refine ⟨2 * (4:ℝ)^p, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 1,logarithm_tends.eventually (eventually_ge_atTop 1)]
    with n hn hl
  obtain ⟨h₁,h₂,h₃⟩ := ceiling hn hl
  have hl' : 0 ≤ lg n := by linarith
  refine ⟨h₁,?_,?_⟩
  · exact (Real.rpow_le_rpow hl' h₂ hp.le).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · rw [mul_assoc, ← Real.mul_rpow (by norm_num) hl']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₃ hp.le) (by norm_num)

-- uses: ceiling logarithm_tends slow
theorem accurate_poly : Accurate (fun n : ℕ => ((n : ℝ) / lg n)^(1/4 : ℝ))
    (fun n => n / roundsLog n) (1/4) := by
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1,logarithm_tends.eventually (eventually_ge_atTop 1),
    slow 1 1 8 (by norm_num) (by norm_num)] with n hn hl hn'
  rw [Real.rpow_one, Real.rpow_one] at hn'
  obtain ⟨h₁,h₂,h₃⟩ := ceiling hn hl
  let b := n / roundsLog n
  have hb : 1 ≤ b := Nat.div_pos (by
    exact_mod_cast (show (roundsLog n : ℝ) ≤ n by linarith)) h₁
  have hl' : 0 < lg n := by linarith
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h₄ : (b:ℝ) ≤ (n:ℝ) / lg n := by
    rw [le_div_iff₀ hl']
    apply (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b)).trans
    exact_mod_cast Nat.div_mul_le_self n (roundsLog n)
  have h₅ : (n:ℝ) / lg n ≤ 8 * b := by
    rw [div_le_iff₀ hl']
    calc
      _ ≤ (roundsLog n:ℝ) * (b + 1) := by exact_mod_cast (Nat.lt_mul_div_succ n h₁).le
      _ ≤ 4 * lg n * (2 * b) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨hb,?_,?_⟩
  · calc
      _ ≤ (8 * (b:ℝ))^(1/4 : ℝ) := Real.rpow_le_rpow (by positivity) h₅ (by norm_num)
      _ = (8:ℝ)^(1/4 : ℝ) * (b:ℝ)^(1/4 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 8 * (b:ℝ)^(1/4 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (8:ℝ))
          (by norm_num : (1/4:ℝ) ≤ 1)
  · exact mul_le_mul (by norm_num) (Real.rpow_le_rpow (Nat.cast_nonneg b) h₄
      (by norm_num : (0:ℝ) ≤ 1/4)) (by positivity) (by norm_num)

-- uses: half logarithm_tends
theorem poly_tends : Tendsto (fun n : ℕ => ((n : ℝ) / lg n)^(1/4 : ℝ)) atTop atTop := by
  apply (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [half,logarithm_tends.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n h₁ hl hn
  rw [le_div_iff₀ (by linarith : 0 < lg n)]
  calc
    _ ≤ (n:ℝ)^(1/2 : ℝ) * (n:ℝ)^(1/2 : ℝ) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

-- uses: logarithm_tends slow
theorem log_profile {p : ℝ} (hp : 0 < p) :
    let f := fun n : ℕ => (n : ℝ) / lg n ^ p
    let g := fun n : ℕ => lg n ^ p
    Tendsto g atTop atTop ∧ Tendsto f atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, f n * g n = n ∧ g n ^ 3 ≤ f n ∧ (n : ℝ) ≤ f n ^ 2 := by
  intro f g
  have ht : Tendsto g atTop atTop := (tendsto_rpow_atTop hp).comp logarithm_tends
  have hs : ∀ᶠ n : ℕ in atTop, f n * g n = n ∧ g n ^ 3 ≤ f n ∧ g n ≤ f n := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1), logarithm_tends.eventually
      (eventually_ge_atTop 1), slow (p*4) 1 1 (by norm_num) (by norm_num)] with n hg hl hn
    have hg' : 0 < g n := by linarith
    have eq : g n ^ 4 = lg n ^ (p*4) := by
      simpa [g] using (Real.rpow_mul_natCast (by linarith : 0 ≤ lg n) p 4).symm
    rw [one_mul,Real.rpow_one,← eq] at hn
    have h₁ : g n ^ 3 ≤ f n := by
      change g n ^ 3 ≤ (n:ℝ) / g n
      rwa [le_div_iff₀ hg',← pow_succ]
    exact ⟨div_mul_cancel₀ _ hg'.ne',h₁,le_trans (by
      simpa using pow_le_pow_right₀ hg (by decide : 1 ≤ 3)) h₁⟩
  refine ⟨ht,tendsto_atTop_mono' _ (hs.mono fun n h => h.2.2) ht,?_⟩
  filter_upwards [hs,ht.eventually (eventually_ge_atTop 1)] with n h hg
  refine ⟨h.1,h.2.1,?_⟩
  rw [← h.1,pow_two]
  exact mul_le_mul_of_nonneg_left h.2.2 (by linarith [h.2.2])

-- uses: poly_tends logarithm_tends
theorem poly_profile :
    let f := fun n : ℕ => (n : ℝ)^(3/4 : ℝ) * lg n^(1/4 : ℝ)
    let g := fun n : ℕ => ((n : ℝ) / lg n)^(1/4 : ℝ)
    Tendsto f atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, f n * g n = n ∧ g n ^ 3 ≤ f n ∧
      f n ≤ n ∧ lg n * g n ^ 3 = f n := by
  intro f g
  have hs : ∀ᶠ n : ℕ in atTop, f n * g n = n ∧ g n ^ 3 ≤ f n ∧
      f n ≤ n ∧ lg n * g n ^ 3 = f n := by
    filter_upwards [logarithm_tends.eventually (eventually_ge_atTop 1),
      poly_tends.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with n hl hg hn
    have hn' : 0 < (n : ℝ) := by positivity
    have hl' : 0 < lg n := by linarith
    change 1 ≤ g n at hg
    have hf : 0 ≤ f n := by unfold f; positivity
    have eg : g n = (n : ℝ)^(1/4 : ℝ) / lg n^(1/4 : ℝ) :=
      Real.div_rpow hn'.le hl'.le _
    have he : f n * g n = n := by
      rw [eg]
      unfold f
      have h : (n:ℝ)^(3/4 : ℝ) * (n:ℝ)^(1/4 : ℝ) = n := by
        rw [← Real.rpow_add hn']
        norm_num
      field_simp
      exact h
    have he' : lg n * g n ^ 3 = f n := by
      have h₄ : g n ^ 4 = (n : ℝ) / lg n := by
        simpa [g] using
          (Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ) / lg n) (1/4) 4).symm
      apply mul_right_cancel₀ (by linarith : g n ≠ 0)
      rw [he, mul_assoc, ← pow_succ, h₄, mul_div_cancel₀ _ hl'.ne']
    exact ⟨he, (le_mul_of_one_le_left (by positivity) hl).trans_eq he',
      (le_mul_of_one_le_right hf hg).trans_eq he, he'⟩
  refine ⟨tendsto_atTop_mono' _ ?_ poly_tends,hs⟩
  filter_upwards [hs,poly_tends.eventually (eventually_ge_atTop 1)] with n h hg
  exact le_trans (by simpa [g] using pow_le_pow_right₀ hg (by decide : 1 ≤ 3)) h.2.1

end SantaClaus.SATLogRates
