import RandomizedProportionalCake.Upper.BurntWitness
import RandomizedProportionalCake.Upper.GoodsGainLaw

/-!
# Burnt gain and discard estimates

All agents use the same average-cost smoothed cell law. Only the aggregate
mass and smoothing enter the divisor of the offered work; neither a zero
individual cost nor a zero cell mean creates an undefined offer. The
reduced option draws are inputs, not an oracle replay.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.BurntGainLaw

open FairDivision.Cake

open Rounding TrialTest BurntWitness MeasureTheory Set
open GoodsGainLaw (otherLoad discarded discarded_measurable)
open Parameters (RoundParameters K δ)
open Thresholds (MassTable)
open scoped BigOperators ENNReal

def probability {k : ℕ} (p : RoundParameters) (M : MassTable k (p.cells k))
    (j : Fin (p.cells k)) : ℝ := (M.mean j+p.s k)/p.Z k

def gain {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (θ d : Fin b → ℝ) (i : Fin k) (j : Fin b) : ℝ :=
  if M.mass i j < θ j then shiftGain p M d i j else 0

def load {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (θ : Fin b → ℝ) (i : Fin k) (j : Fin b) : ℝ :=
  if M.mass i j < θ j then burntWork p M j else 0

structure Setup {k : ℕ} (p : RoundParameters) (M : MassTable k (p.cells k))
    (w : Amounts k) (a : ℝ) (θ d : Fin (p.cells k) → ℝ) : Prop where
  params : p.Valid
  large : 2*p.g ≤ k
  weights : WeightsValid w a
  threshold : Thresholds.Threshold .burntCake M θ
  baseline : ∀ j, θ j ≤ d j

private theorem K_pos : 0 < K := by norm_num [K]
private theorem delta_pos : 0 < δ := by norm_num [δ,K]

section Finite
variable {k : ℕ} {p : RoundParameters} {M : MassTable k (p.cells k)} {w : Amounts k}
variable {a : ℝ} {θ d : Fin (p.cells k) → ℝ} (h : Setup p M w a θ d)

local notation "s" => (p.s k)
local notation "Z" => (p.Z k)
local notation "π" => (probability p M)
local notation "G" => (gain p M θ d)
local notation "C" => (load p M θ)
local notation "Q" => (burntWork p M)

include h
private theorem k_pos : 0 < k := by
  have hg := (Parameters.trial_bounds p h.params h.large).g_pos
  have := h.large
  omega

private theorem k_pos_real : 0 < (k : ℝ) := by exact_mod_cast (k_pos h)
private theorem Z_pos : 0 < Z := zero_lt_one.trans_le
  (Parameters.trial_bounds p h.params h.large).one_le_Z
private theorem s_pos : 0 < s := div_pos (Parameters.ell_pos h.params) (k_pos_real h)

omit h in
private theorem mean_nonneg (j : Fin (p.cells k)) : 0 ≤ M.mean j :=
  div_nonneg (Finset.sum_nonneg fun i _ => M.nonneg i j) (by positivity)

private theorem strict_count (j : Fin (p.cells k)) :
    ((Finset.univ.filter fun i => M.mass i j < θ j).card : ℝ) < δ*(k : ℝ) := by
  have hc := (h.threshold j).2
  change ((Finset.univ.filter fun i => -θ j < -M.mass i j).card : ℝ) < δ*k at hc
  simpa only [neg_lt_neg_iff] using hc

/-- The large complement of the strict lower tail controls the threshold. -/
theorem threshold_le_two_mean (j : Fin (p.cells k)) : θ j ≤ 2*M.mean j := by
  by_cases ht : 0 ≤ θ j
  · let S := Finset.univ.filter fun i => θ j ≤ M.mass i j
    have hc := Finset.card_filter_add_card_filter_not
      («s» := (Finset.univ : Finset (Fin k))) (p := fun i => M.mass i j < θ j)
    have hcR : ((Finset.univ.filter fun i => M.mass i j < θ j).card : ℝ) +
        (S.card : ℝ) = k := by
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hc
      exact_mod_cast hc
    have hδ : δ ≤ 1/2 := by norm_num [δ,K]
    have hδk := mul_le_mul_of_nonneg_right hδ (k_pos_real h).le
    have hsize : (k : ℝ)/2 ≤ (S.card : ℝ) := by linarith [strict_count h j]
    have htotal : ((k : ℝ)/2)*θ j ≤ ∑ i, M.mass i j := by
      calc
        _ ≤ (S.card : ℝ)*θ j := mul_le_mul_of_nonneg_right hsize ht
        _ = ∑ _i ∈ S, θ j := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, M.mass i j := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun i _ _ => M.nonneg i j)
    unfold MassTable.mean
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (k_pos_real h)).2
    linarith
  · have hm := mean_nonneg (M := M) j
    linarith

theorem probability_floor (j : Fin (p.cells k)) : p.ell/(2*k) ≤ π j := by
  have hs := s_pos h
  have hZ := (Parameters.trial_bounds p h.params h.large).Z_le_two
  calc
    _ = s/2 := by unfold RoundParameters.s; rw [div_div, mul_comm]
    _ ≤ s/Z := div_le_div_of_nonneg_left hs.le (Z_pos h) hZ
    _ ≤ π j := div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (mean_nonneg (M := M) j)) (Z_pos h).le

theorem probability_pos (j : Fin (p.cells k)) : 0 < π j :=
  div_pos (add_pos_of_nonneg_of_pos (mean_nonneg (M := M) j) (s_pos h)) (Z_pos h)

/-- A zero-mean cell is sampled by smoothing, but it never has an eligible offer. -/
theorem zero_mean_inactive (j : Fin (p.cells k)) (hj : M.mean j = 0) (i : Fin k) :
    0 < π j ∧ G i j = 0 ∧ C i j = 0 := by
  have hθ := threshold_le_two_mean h j
  have hn : ¬ M.mass i j < θ j := by linarith [M.nonneg i j]
  exact ⟨probability_pos h j, by simp [gain,hn], by simp [load,hn]⟩

private theorem work_pos (j : Fin (p.cells k)) : 0 < Q j := by
  have hk := k_pos_real h
  have hs := s_pos h
  have hm := mean_nonneg (M := M) j
  unfold burntWork
  positivity

private theorem work_le_quarter (j : Fin (p.cells k)) : Q j ≤ p.γ/4 := by
  have hk := k_pos_real h
  have hs := s_pos h
  have he := Parameters.ell_pos h.params
  have hm := mean_nonneg (M := M) j
  calc
    Q j ≤ 1/(8*(k : ℝ)*s) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) (by positivity))
    _ = 1/(8*p.ell) := by unfold RoundParameters.s; field_simp [hk.ne', he.ne']
    _ ≤ _ := Parameters.inverse_eight_ell_le h.params

/-- The offer fits both the workload allowance and the individual half-weight cap. -/
theorem gain_load_bounds (i : Fin k) (j : Fin (p.cells k)) :
    0 ≤ G i j ∧ 0 ≤ C i j ∧ C i j ≤ p.γ/4 ∧ M.mass i j*C i j ≤ w i/2 := by
  have hk := k_pos_real h
  have hγ := h.params.gamma_pos
  by_cases hi : M.mass i j < θ j
  · simp only [gain, load, ite_eq_left hi, shiftGain]
    exact ⟨mul_nonneg hk.le (mul_nonneg (sub_nonneg.mpr (hi.le.trans (h.baseline j)))
      (work_pos h j).le), (work_pos h j).le, work_le_quarter h j,
      retained_cost_cap h.params (k_pos h) M w a h.weights i j
        (hi.le.trans (threshold_le_two_mean h j))⟩
  · simp only [gain, load, ite_eq_right hi, le_refl, true_and, mul_zero]
    have hw := h.weights.1.trans_le (h.weights.2.2 i).1
    exact ⟨by positivity, by positivity⟩

private theorem probability_work (j : Fin (p.cells k)) : π j*Q j = 1/(8*(k : ℝ)*Z) := by
  have hn : 0 < M.mean j+s := add_pos_of_nonneg_of_pos (mean_nonneg (M := M) j) (s_pos h)
  unfold probability burntWork
  field_simp [hn.ne', (k_pos_real h).ne', (Z_pos h).ne']

private theorem weighted_gain_eq (i : Fin k) (j : Fin (p.cells k)) (hi : M.mass i j < θ j) :
    π j*G i j = (1/(8*Z))*(d j-M.mass i j) := by
  rw [gain, ite_eq_left hi, shiftGain]
  calc
    _ = ((k : ℝ)*(d j-M.mass i j))*(π j*Q j) := by ring
    _ = _ := by rw [probability_work h j]; field_simp [(k_pos_real h).ne', (Z_pos h).ne']

/-- Expected savings conditional on making a suggestion are at least `L_i/16`. -/
theorem expected_gain_ge (i : Fin k) :
    Thresholds.excess .burntCake M θ i/16 ≤ ∑ j, π j*G i j := by
  let L (j : Fin (p.cells k)) := max 0 (θ j-M.mass i j)
  have hp (j : Fin (p.cells k)) :
      Thresholds.better .burntCake (M.mass i j)-Thresholds.better .burntCake (θ j) =
        θ j-M.mass i j := by simp only [Thresholds.better]; ring
  have hsum : Thresholds.excess .burntCake M θ i/16 = ∑ j, L j/16 := by
    simp only [Thresholds.excess, hp, L, div_eq_mul_inv, Finset.sum_mul]
  rw [hsum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hi : M.mass i j < θ j
  · have hZ := (Parameters.trial_bounds p h.params h.large).Z_le_two
    have hcoef : (1/16 : ℝ) ≤ 1/(8*Z) := div_le_div_of_nonneg_left (by norm_num)
      (by have := Z_pos h; positivity) (by linarith)
    have hn : 0 ≤ θ j-M.mass i j := sub_nonneg.mpr hi.le
    rw [weighted_gain_eq h i j hi]
    calc
      _ = (1/16)*(θ j-M.mass i j) := by simp only [L,max_eq_right hn]; ring
      _ ≤ (1/(8*Z))*(θ j-M.mass i j) := mul_le_mul_of_nonneg_right hcoef hn
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right (h.baseline j) _) (by positivity)
  · simp [L, gain, hi, max_eq_left (sub_nonpos.mpr (le_of_not_gt hi))]


/-- The strict lower-tail count controls total expected work over any subset. -/
theorem others_mean_le (j : Fin (p.cells k)) (U : Finset (Fin k)) :
    (∑ i ∈ U, K*p.γ*π j*C i j) ≤ K*p.γ*δ/8 := by
  let S := Finset.univ.filter fun i => M.mass i j < θ j
  let c := K*p.γ/(8*(k : ℝ))
  have hγ := h.params.gamma_pos
  have hK := K_pos
  have hk := k_pos_real h
  have hz := (Parameters.trial_bounds p h.params h.large).one_le_Z
  have hn : 0 ≤ c := by dsimp [c]; positivity
  have hpt (i : Fin k) : K*p.γ*π j*C i j ≤ if M.mass i j < θ j then c else 0 := by
    by_cases hi : M.mass i j < θ j
    · rw [load, ite_eq_left hi, ite_eq_left hi, mul_assoc (K*p.γ), probability_work h j]
      have he : 1/(8*(k : ℝ)*Z) ≤ 1/(8*(k : ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hh := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 8*(k : ℝ))
        simpa using hh
      calc
        _ ≤ (K*p.γ)*(1/(8*(k : ℝ))) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = c := by dsimp [c]; ring
    · simp [load,hi]
  calc
    _ ≤ ∑ i : Fin k, K*p.γ*π j*C i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun i _ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg hK.le hγ.le) (probability_pos h j).le)
          (gain_load_bounds h i j).2.1)
    _ ≤ ∑ i : Fin k, if M.mass i j < θ j then c else 0 :=
      Finset.sum_le_sum fun i _ => hpt i
    _ = (S.card : ℝ)*c := by rw [← Finset.sum_filter]; simp [S,nsmul_eq_mul]
    _ ≤ δ*k*c := mul_le_mul_of_nonneg_right (strict_count h j).le hn
    _ = _ := by dsimp [c]; field_simp [hk.ne']

end Finite

/-- Pure inequalities used before applying the finite retained-gain lemma. -/
theorem burnt_gain_bounds {k : ℕ} (p : RoundParameters) (hp : p.Valid) (hk : 2*p.g ≤ k)
    (M : MassTable k (p.cells k)) (w : Amounts k) (a : ℝ) (hw : WeightsValid w a)
    (θ d : Fin (p.cells k) → ℝ) (hθ : Thresholds.Threshold .burntCake M θ)
    (hd : ∀ j, θ j ≤ d j) :
    (∀ j, θ j ≤ 2*M.mean j) ∧ (∀ j, p.ell/(2*k) ≤ probability p M j) ∧
    (∀ i j, 0 ≤ gain p M θ d i j ∧ 0 ≤ load p M θ i j ∧ load p M θ i j ≤ p.γ/4 ∧
       M.mass i j*load p M θ i j ≤ w i/2) ∧
    (∀ i, Thresholds.excess .burntCake M θ i/16 ≤ ∑ j, probability p M j*gain p M θ d i j) ∧
    ∀ (j : Fin (p.cells k)) (U : Finset (Fin k)),
      (∑ i ∈ U, K*p.γ*probability p M j*load p M θ i j) ≤ K*p.γ*δ/8 := by
  let h : Setup p M w a θ d := ⟨hp,hk,hw,hθ,hd⟩
  exact ⟨threshold_le_two_mean h,probability_floor h,gain_load_bounds h,expected_gain_ge h,
    others_mean_le h⟩

/-- Conditional Markov without normalizing a potentially null event. -/
theorem discard_of_restricted_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : RoundParameters) (hp : p.Valid) (E : Set Ω) (hE : MeasurableSet E)
    (Y : Ω → ℝ) (own : ℝ) (hown : own ≤ p.γ/4)
    (hY : Integrable Y (μ.restrict E)) (hn : ∀ ω, 0 ≤ Y ω)
    (hmean : (∫ ω in E, Y ω ∂μ) ≤ (K*p.γ*δ/8)*μ.real E) :
    μ (E ∩ {ω | p.γ/2 < own + Y ω}) ≤ ENNReal.ofReal (K*δ/2)*μ E := by
  let ν := μ.restrict E
  let T := {ω | p.γ/4 ≤ Y ω}
  have hsub : {ω | p.γ/2 < own + Y ω} ⊆ T := by
    intro ω hω
    change p.γ/2 < own + Y ω at hω
    change p.γ/4 ≤ Y ω
    linarith
  have hmk : p.γ/4 * ν.real T ≤ ∫ ω, Y ω ∂ν :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all ν hn) hY (p.γ/4)
  have hγ := hp.gamma_pos
  have hreal : ν.real T ≤ (K*δ/2)*μ.real E := by
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < p.γ/4)).mp
    calc
      _ ≤ (K*p.γ*δ/8)*μ.real E := hmk.trans hmean
      _ = _ := by ring
  have hnE : 0 ≤ K*δ/2 := by have := K_pos; have := delta_pos; positivity
  calc
    _ = ν {ω | p.γ/2 < own + Y ω} := by
      dsimp [ν]
      rw [Measure.restrict_apply' hE, inter_comm]
    _ ≤ ν T := measure_mono hsub
    _ = ENNReal.ofReal (ν.real T) := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    _ ≤ ENNReal.ofReal ((K*δ/2)*μ.real E) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_mul hnE, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- A measured zero cost can be strictly eligible and offers strictly
positive work, at zero settlement cost. -/
theorem zero_cost_offer {k : ℕ} {p : RoundParameters} {M : MassTable k (p.cells k)}
    {w : Amounts k} {a : ℝ} {θ d : Fin (p.cells k) → ℝ} (h : Setup p M w a θ d)
    (i : Fin k) (j : Fin (p.cells k)) (hz : M.mass i j = 0) (hθ : 0 < θ j) :
    load p M θ i j = burntWork p M j ∧ 0 < load p M θ i j ∧
      M.mass i j*load p M θ i j = 0 := by
  have hi : M.mass i j < θ j := hz.symm ▸ hθ
  have hl : load p M θ i j = burntWork p M j := ite_eq_left hi
  exact ⟨hl, (work_pos h j).trans_eq hl.symm, by rw [hz, zero_mul]⟩

/-- The burnt conditional discard bound for independent reduced option draws.
No independence of the discard sets themselves is required. -/
theorem burnt_discard_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {p : RoundParameters}
    [MeasurableSpace (Option (Fin (p.cells k)))]
    [MeasurableSingletonClass (Option (Fin (p.cells k)))]
    {M : MassTable k (p.cells k)} {w : Amounts k} {a : ℝ} {θ d : Fin (p.cells k) → ℝ}
    (h : Setup p M w a θ d) (agent : ι ↪ Fin k) (draw : ι → Ω → Option (Fin (p.cells k)))
    (hm : ∀ i, Measurable (draw i)) (hi : ProbabilityTheory.iIndepFun draw μ)
    (hlaw : ∀ i j, μ (RetainedGain.fiber (draw i) j) =
      ENNReal.ofReal (K*p.γ*probability p M j)) (i : ι) (j : Fin (p.cells k)) :
    let c (l : ι) (t : Fin (p.cells k)) := load p M θ (agent l) t
    let E := RetainedGain.fiber (draw i) j
    μ (E ∩ discarded p.γ draw c i) ≤ ENNReal.ofReal (K*δ/2)*μ E := by
  let c (l : ι) (t : Fin (p.cells k)) := load p M θ (agent l) t
  let E := RetainedGain.fiber (draw i) j
  let U := Finset.univ.erase i
  let Y := otherLoad draw c i j
  have hmeas (l : ι) : MeasurableSet (RetainedGain.fiber (draw l) j) :=
    hm l (measurableSet_singleton (some j))
  have hE : MeasurableSet E := hmeas i
  have htermInt (l : ι) : Integrable
      ((RetainedGain.fiber (draw l) j).indicator (fun _ => c l j)) (μ.restrict E) :=
    (integrable_const _).indicator (hmeas l)
  have hY : Integrable Y (μ.restrict E) := integrable_finsetSum _ fun l _ => htermInt l
  have hn (ω : Ω) : 0 ≤ Y ω := by
    apply Finset.sum_nonneg
    intro l _
    apply Set.indicator_nonneg
    intro _ _
    exact (gain_load_bounds h (agent l) j).2.1
  have hterm (l : ι) (hl : l ∈ U) :
      (∫ ω in E, (RetainedGain.fiber (draw l) j).indicator (fun _ => c l j) ω ∂μ) =
        μ.real E * (K*p.γ*probability p M j*c l j) := by
    have hne : l ≠ i := (Finset.mem_erase.mp hl).1
    have hf : μ (RetainedGain.fiber (draw l) j ∩ E) = μ (RetainedGain.fiber (draw l) j)*μ E :=
      (hi.indepFun hne).measure_inter_preimage_eq_mul {some j} {some j}
        (measurableSet_singleton _) (measurableSet_singleton _)
    have hrate : 0 ≤ K*p.γ*probability p M j :=
      mul_nonneg (mul_nonneg K_pos.le h.params.gamma_pos.le) (probability_pos h j).le
    rw [integral_indicator_const _ (hmeas l), smul_eq_mul, measureReal_def,
      Measure.restrict_apply' hE, hf, hlaw l j, ENNReal.toReal_mul, ENNReal.toReal_ofReal hrate]
    change (K*p.γ*probability p M j)*μ.real E*c l j = _
    ring
  have hB := others_mean_le h j (U.map agent)
  rw [Finset.sum_map] at hB
  have hmean : (∫ ω in E, Y ω ∂μ) ≤ (K*p.γ*δ/8)*μ.real E := by
    change (∫ ω in E, ∑ l ∈ U, (RetainedGain.fiber (draw l) j).indicator (fun _ => c l j) ω ∂μ) ≤ _
    rw [integral_finsetSum _ (fun l _ => htermInt l)]
    calc
      _ = ∑ l ∈ U, μ.real E * (K*p.γ*probability p M j*c l j) := Finset.sum_congr rfl hterm
      _ = μ.real E * ∑ l ∈ U, K*p.γ*probability p M j*c l j := (Finset.mul_sum ..).symm
      _ ≤ μ.real E * (K*p.γ*δ/8) := mul_le_mul_of_nonneg_left hB ENNReal.toReal_nonneg
      _ = _ := mul_comm _ _
  have hsub : E ∩ discarded p.γ draw c i ⊆ E ∩ {ω | p.γ/2 < c i j + Y ω} := by
    intro ω hω
    obtain ⟨hf,hd⟩ := hω
    obtain ⟨l,hl,ht⟩ := Set.mem_iUnion.mp hd
    have hjl : j = l := Option.some.inj ((show draw i ω = some j from hf).symm.trans hl)
    subst l
    exact ⟨hf,ht⟩
  exact (measure_mono hsub).trans (discard_of_restricted_mean μ p h.params E hE Y (c i j)
    (gain_load_bounds h (agent i) j).2.2.1 hY hn hmean)

open Classical in
/-- Apply the audited retained-gain theorem to the average-smoothed burnt
law. Strict eligibility and zero workload on all other offers are built in. -/
theorem burnt_retained_gain_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {p : RoundParameters}
    [MeasurableSpace (Option (Fin (p.cells k)))]
    [MeasurableSingletonClass (Option (Fin (p.cells k)))]
    {M : MassTable k (p.cells k)} {w : Amounts k} {a : ℝ} {θ d : Fin (p.cells k) → ℝ}
    (h : Setup p M w a θ d) (agent : ι ↪ Fin k) (draw : ι → Ω → Option (Fin (p.cells k)))
    (hm : ∀ i, Measurable (draw i)) (hi : ProbabilityTheory.iIndepFun draw μ)
    (hlaw : ∀ i j, μ (RetainedGain.fiber (draw i) j) =
      ENNReal.ofReal (K*p.γ*probability p M j)) (L : ℝ) (hL : 0 < L)
    (hex : (k : ℝ)/20 ≤ ((Finset.univ.filter fun i =>
      L ≤ Thresholds.excess .burntCake M θ (agent i)).card : ℝ)) :
    let c (i : ι) := load p M θ (agent i)
    let g (i : ι) := gain p M θ d (agent i)
    μ {ω | (∑ i, if ω ∈ discarded p.γ draw c i then 0 else (draw i ω).elim 0 (g i)) <
      K*p.γ*k*L/1280} ≤ ENNReal.ofReal (1280/(K*p.γ*p.ell) + 2*K*δ) := by
  let c (i : ι) := load p M θ (agent i)
  let g (i : ι) := gain p M θ d (agent i)
  let π := probability p M
  have hmean : (k : ℝ)/20 ≤ ((Finset.univ.filter fun i => L/16 ≤ ∑ j, π j*g i j).card : ℝ) := by
    have hsub : (Finset.univ.filter fun i => L ≤ Thresholds.excess .burntCake M θ (agent i)) ⊆
        (Finset.univ.filter fun i => L/16 ≤ ∑ j, π j*g i j) := by
      intro i hi'
      have hhi := (Finset.mem_filter.mp hi').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (div_le_div_of_nonneg_right hhi (by norm_num)).trans (expected_gain_ge h (agent i))⟩
    exact hex.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hb := RetainedGain.retained_gain_bound μ k (K*p.γ) p.ell L (K*δ/2)
    (k_pos h) (mul_pos K_pos h.params.gamma_pos) (Parameters.ell_pos h.params) hL
    (by have := K_pos; have := delta_pos; positivity) draw g (discarded p.γ draw c) (fun _ => π) hm
    (discarded_measurable _ _ _ hm) hi (fun i j => (gain_load_bounds h (agent i) j).1)
    (fun i j => ⟨probability_floor h j, hlaw i j⟩) hmean
    (fun i j _ => burnt_discard_bound μ h agent draw hm hi hlaw i j)
  simpa only [show (4 : ℝ)*(K*δ/2) = 2*K*δ by ring] using hb

end RandomizedProportionalCake.Upper.BurntGainLaw
