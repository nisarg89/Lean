import RandomizedProportionalCake.Upper.ProbeMoments

/-!
# Appendix parameters for both rounds

The choices are independent of the agent count and the profile. The probe
constants are the verified polynomial-geometric constants from `ProbeMoments`.
The bounds here are arithmetic only; they make no assumption about replay.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.Parameters

structure RoundParameters where
  γ : ℝ
  g : ℕ
  B : ℕ
  C₀ : ℕ
  C₁ : ℝ
  C₃ : ℝ

def K : ℝ := 8192
def δ : ℝ := 1 / (8192 * K)
def η : ℝ := 1 / 256

private theorem K_pos : 0 < K := by norm_num [K]
private theorem δ_pos : 0 < δ := by norm_num [δ, K]
private theorem η_pos : 0 < η := by norm_num [η]

abbrev probeConstant := ProbeMoments.probeConstant

private theorem probeConstant_nonneg (q : ℕ) : 0 ≤ probeConstant q := by
  have hsum : 0 ≤ ∑' h : ℕ, ProbeMoments.powerGeometric q h :=
    tsum_nonneg fun h => by unfold ProbeMoments.powerGeometric; positivity
  unfold probeConstant ProbeMoments.probeConstant ProbeMoments.momentFactor
  positivity

private def ellAt (γ : ℝ) : ℝ := max (4 / γ) (2^18 / (K * γ))

def RoundParameters.ell (p : RoundParameters) : ℝ := ellAt p.γ
def RoundParameters.cells (p : RoundParameters) (k : ℕ) : ℕ := k / p.g
def RoundParameters.s (p : RoundParameters) (k : ℕ) : ℝ := p.ell / k
def RoundParameters.Z (p : RoundParameters) (k : ℕ) : ℝ := 1 + (p.cells k : ℝ) * p.s k
def RoundParameters.cutoff (p : RoundParameters) : ℕ := ⌈2 * (p.g : ℝ) / η⌉₊
def RoundParameters.Cstar (p : RoundParameters) : ℝ :=
  4 * (1 + 2 * p.ell / δ)^3 + 768 * (p.g : ℝ)^2 / δ^3

def RoundParameters.Cfour (p : RoundParameters) : ℝ :=
  9 * (8 + (25 / 2) * p.C₃ * (p.g : ℝ)^2 / p.γ^3 + 192 * (p.g : ℝ)^2)

structure RoundParameters.Valid (p : RoundParameters) : Prop where
  probe_one : probeConstant 1 ≤ p.C₁
  probe_three : probeConstant 3 ≤ p.C₃
  gamma_pos : 0 < p.γ
  gamma_scale : p.γ ≤ δ / (1600 * (1 + p.C₁))
  gamma_le_half : p.γ ≤ 1 / 2
  passes : (1 - p.γ / 2)^p.B ≤ η
  ell_le_g : p.ell ≤ p.g
  inv_gamma_le_g : 1 / p.γ ≤ p.g
  passes_le_g : 12 * (p.B : ℝ) / η ≤ p.g
  goods_cap : 800 * p.Cstar ≤ p.C₀
  burnt_cap : 100 * p.Cfour ≤ p.C₀

theorem parameters_exist : ∃ p : RoundParameters, p.Valid := by
  let c₁ := probeConstant 1
  let c₃ := probeConstant 3
  have hc₁ : 0 ≤ c₁ := probeConstant_nonneg 1
  let γ := δ / (1600 * (1 + c₁))
  have hγ : 0 < γ := div_pos δ_pos (by positivity)
  have hsmall : γ ≤ δ / 1600 := by
    exact div_le_div_of_nonneg_left δ_pos.le (by norm_num) (by linarith)
  have hhalf : γ ≤ 1/2 := hsmall.trans (by norm_num [δ, K])
  obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one η_pos (show 1 - γ/2 < 1 by linarith)
  let envelope := max (ellAt γ) (max (1 / γ) (12 * (B : ℝ) / η))
  let g := ⌈envelope⌉₊
  have hbound : envelope ≤ (g : ℝ) := Nat.le_ceil _
  let p₀ : RoundParameters := ⟨γ, g, B, 0, c₁, c₃⟩
  let cap := max (800 * p₀.Cstar) (100 * p₀.Cfour)
  let p : RoundParameters := { p₀ with C₀ := ⌈cap⌉₊ }
  have hcap : cap ≤ (p.C₀ : ℝ) := Nat.le_ceil _
  refine ⟨p, ⟨le_rfl, le_rfl, hγ, le_rfl, hhalf, hB.le, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (le_max_left _ _).trans hbound
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hbound
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hbound
  · exact (le_max_left _ _).trans hcap
  · exact (le_max_right _ _).trans hcap

theorem cutoff_ge (p : RoundParameters) : 2*(p.g : ℝ) ≤ η*(p.cutoff : ℝ) := by
  have hc : 2*(p.g : ℝ)/η ≤ (p.cutoff : ℝ) := Nat.le_ceil _
  simpa [mul_comm] using (div_le_iff₀ η_pos).mp hc

private theorem C₁_nonneg {p : RoundParameters} (hp : p.Valid) : 0 ≤ p.C₁ :=
  (probeConstant_nonneg 1).trans hp.probe_one

private theorem gamma_budget {p : RoundParameters} (hp : p.Valid) :
    p.γ * (1600 * (1 + p.C₁)) ≤ δ := by
  have hc := C₁_nonneg hp
  exact (le_div_iff₀ (by positivity : 0 < 1600 * (1 + p.C₁))).mp hp.gamma_scale

private theorem gamma_small {p : RoundParameters} (hp : p.Valid) : 1600 * p.γ ≤ δ := by
  have hc := mul_nonneg hp.gamma_pos.le (C₁_nonneg hp)
  nlinarith [gamma_budget hp]

theorem ell_pos {p : RoundParameters} (hp : p.Valid) : 0 < p.ell :=
  (div_pos (by norm_num : (0 : ℝ) < 4) hp.gamma_pos).trans_le (le_max_left _ _)

theorem rate_lt_one {p : RoundParameters} (hp : p.Valid) : K * p.γ < 1 := by
  have h := gamma_small hp
  norm_num [K, δ] at h ⊢
  linarith

theorem inverse_ell_le {p : RoundParameters} (hp : p.Valid) : 1 / p.ell ≤ p.γ / 4 := by
  have hc : 4 / p.γ ≤ p.ell := le_max_left _ _
  have hprod := (div_le_iff₀ hp.gamma_pos).mp hc
  apply (div_le_iff₀ (ell_pos hp)).2
  nlinarith

theorem inverse_eight_ell_le {p : RoundParameters} (hp : p.Valid) :
    1 / (8 * p.ell) ≤ p.γ / 4 := by
  have he := ell_pos hp
  exact (div_le_div_of_nonneg_left (by norm_num) he (by linarith)).trans (inverse_ell_le hp)

theorem gain_failure_lt {p : RoundParameters} (hp : p.Valid) :
    1280/(K*p.γ*p.ell) + 24*K*δ < 1/100 := by
  have hr := mul_pos K_pos hp.gamma_pos
  have hcap : 2^18 / (K*p.γ) ≤ p.ell := le_max_right _ _
  have hden : (2 : ℝ)^18 ≤ K*p.γ*p.ell := by
    simpa [mul_comm] using (div_le_iff₀ hr).mp hcap
  calc
    _ ≤ 1280/(2:ℝ)^18 + 24*K*δ :=
      add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden) le_rfl
    _ < _ := by norm_num [K, δ]

structure TrialBounds (p : RoundParameters) (k : ℕ) : Prop where
  g_pos : 0 < p.g
  cells_ge_two : 2 ≤ p.cells k
  ell_pos : 0 < p.ell
  rate_pos : 0 < K * p.γ
  rate_lt_one : K * p.γ < 1
  inverse_ell_le : 1 / p.ell ≤ p.γ / 4
  inverse_eight_ell_le : 1 / (8 * p.ell) ≤ p.γ / 4
  cells_le : (p.cells k : ℝ) ≤ p.γ * k
  one_le_Z : 1 ≤ p.Z k
  Z_le_two : p.Z k ≤ 2
  goods_list_cap : 4*p.γ*k + 2*(p.cells k : ℝ) ≤ min (δ*k/2) ((k : ℝ)/20)
  burnt_probe_floor_cap : (⌊δ*(k : ℝ)/4⌋₊ : ℝ) ≤ min (δ*k/2) ((k : ℝ)/20)
  burnt_expected_probe_cap : p.C₁*((p.cells k : ℝ) + p.γ*k) < δ*k/800
  delta_agents_ge : 3200 ≤ δ*k
  probe_floor_ge : δ*k/8 ≤ (⌊δ*(k : ℝ)/4⌋₊ : ℝ)
  probe_markov_le : δ*k/800 ≤ (⌊δ*(k : ℝ)/4⌋₊ : ℝ)/100
  gain_failure_lt : 1280/(K*p.γ*p.ell) + 24*K*δ < 1/100
  gain_scale_ge : 3 ≤ K/1280

theorem trial_bounds (p : RoundParameters) (hp : p.Valid) {k : ℕ} (hk : 2*p.g ≤ k) :
    TrialBounds p k := by
  have hγ := hp.gamma_pos
  have hγsmall := gamma_small hp
  have he := ell_pos hp
  have hgR : 0 < (p.g : ℝ) := (div_pos (by norm_num) hγ).trans_le hp.inv_gamma_le_g
  have hg : 0 < p.g := by exact_mod_cast hgR
  have hkg : 2 * (p.g : ℝ) ≤ k := by exact_mod_cast hk
  have hkR : 0 < (k : ℝ) := (by positivity : 0 < 2 * (p.g : ℝ)).trans_le hkg
  have hb2 : 2 ≤ p.cells k := (Nat.le_div_iff_mul_le hg).2 hk
  have hbg : (p.cells k : ℝ) * (p.g : ℝ) ≤ k := by
    exact_mod_cast Nat.div_mul_le_self k p.g
  have hgγ : 1 ≤ (p.g : ℝ)*p.γ := (div_le_iff₀ hγ).mp hp.inv_gamma_le_g
  have hb : (p.cells k : ℝ) ≤ p.γ*k := by
    calc
      _ = (p.cells k : ℝ)*1 := by ring
      _ ≤ (p.cells k : ℝ)*((p.g : ℝ)*p.γ) := mul_le_mul_of_nonneg_left hgγ (by positivity)
      _ = ((p.cells k : ℝ)*(p.g : ℝ))*p.γ := by ring
      _ ≤ (k : ℝ)*p.γ := mul_le_mul_of_nonneg_right hbg hγ.le
      _ = _ := mul_comm _ _
  have hZlower : 1 ≤ p.Z k := by
    unfold RoundParameters.Z RoundParameters.s
    exact le_add_of_nonneg_right (by positivity)
  have hZupper : p.Z k ≤ 2 := by
    have hbell : (p.cells k : ℝ)*p.ell ≤ k :=
      (mul_le_mul_of_nonneg_left hp.ell_le_g (by positivity)).trans hbg
    have hfrac : (p.cells k : ℝ)*(p.ell/k) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hkR).2 (by simpa using hbell)
    unfold RoundParameters.Z RoundParameters.s
    linarith
  have hδk : 0 ≤ δ * (k : ℝ) := mul_nonneg δ_pos.le hkR.le
  have hsmallcap : δ*(k : ℝ)/2 ≤ (k : ℝ)/20 := by
    have hδsmall : δ/2 ≤ 1/20 := by norm_num [δ, K]
    have h := mul_le_mul_of_nonneg_right hδsmall hkR.le
    linarith
  have hgoods : 4*p.γ*k + 2*(p.cells k : ℝ) ≤ δ*k/2 := by
    have hc : 6*p.γ ≤ δ/2 := by linarith
    have h := mul_le_mul_of_nonneg_right hc hkR.le
    linarith
  have hburnt : (⌊δ*(k : ℝ)/4⌋₊ : ℝ) ≤ δ*k/2 := by
    have hf := Nat.floor_le (show 0 ≤ δ*(k : ℝ)/4 by positivity)
    linarith
  have hstrict : 2*p.C₁*p.γ < δ/800 := by nlinarith [gamma_budget hp]
  have hprobe : p.C₁*((p.cells k : ℝ)+p.γ*k) < δ*k/800 := by
    calc
      _ ≤ p.C₁*(2*p.γ*k) := mul_le_mul_of_nonneg_left (by linarith) (C₁_nonneg hp)
      _ = (2*p.C₁*p.γ)*k := by ring
      _ < (δ/800)*k := mul_lt_mul_of_pos_right hstrict hkR
      _ = _ := by ring
  have hkγ : 2 ≤ (k : ℝ)*p.γ := by
    calc
      _ = 2*1 := by ring
      _ ≤ 2*((p.g : ℝ)*p.γ) := mul_le_mul_of_nonneg_left hgγ (by norm_num)
      _ = (2*(p.g : ℝ))*p.γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkg hγ.le
  have hdelta : 3200 ≤ δ*k := by
    have h := mul_le_mul_of_nonneg_right hγsmall hkR.le
    linarith
  have hfloor : δ*k/8 ≤ (⌊δ*(k : ℝ)/4⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one (δ*(k : ℝ)/4)
    linarith
  refine ⟨hg, hb2, he, mul_pos K_pos hγ, rate_lt_one hp, inverse_ell_le hp,
    inverse_eight_ell_le hp, hb, hZlower, hZupper, le_min hgoods (hgoods.trans hsmallcap),
    le_min hburnt (hburnt.trans hsmallcap), hprobe, hdelta, hfloor, ?_, gain_failure_lt hp, ?_⟩
  · linarith
  · norm_num [K]

end RandomizedProportionalCake.Upper.Parameters
