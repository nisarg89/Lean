import RandomizedProportionalCake.Upper.GoodsWitness
import FairDivision.Cake.Probability.RetainedGain

/-!
# Goods gain and discard estimates

The calculations use only the frozen finite table, the manuscript formulas,
and the reduced draw law. No oracle replay is involved. Conditional
estimates are stated as intersection bounds, including null conditioning
cells.
-/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.GoodsGainLaw

open FairDivision.Cake

open Rounding TrialTest GoodsWitness MeasureTheory Set
open Parameters (RoundParameters K δ)
open Thresholds (MassTable)
open scoped BigOperators ENNReal

def probability {k : ℕ} (p : RoundParameters) (M : MassTable k (p.cells k)) (i : Fin k)
    (j : Fin (p.cells k)) : ℝ := (M.mass i j+p.s k)/p.Z k

def gain {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k)
    (θ d : Fin b → ℝ) (i : Fin k) (j : Fin b) : ℝ :=
  if θ j < M.mass i j then shiftGain p M w d i j else 0

def load {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k)
    (θ : Fin b → ℝ) (i : Fin k) (j : Fin b) : ℝ :=
  if θ j < M.mass i j then goodsCharge p M w i j else 0

structure Setup {k : ℕ} (p : RoundParameters) (M : MassTable k (p.cells k))
    (w : Amounts k) (a : ℝ) (θ d : Fin (p.cells k) → ℝ) : Prop where
  params : p.Valid
  large : 2*p.g ≤ k
  weights : WeightsValid w a
  threshold : Thresholds.Threshold .cake M θ
  baseline : ∀ j, 0 ≤ d j ∧ d j ≤ θ j

private theorem delta_pos : 0 < δ := by norm_num [δ, K]
private theorem K_pos : 0 < K := by norm_num [K]

section Finite
variable {k : ℕ} {p : RoundParameters} {M : MassTable k (p.cells k)} {w : Amounts k}
variable {a : ℝ} {θ d : Fin (p.cells k) → ℝ} (h : Setup p M w a θ d)

local notation "H" => (goodsCap p M)
local notation "e" => (cappedGoods p M)
local notation "s" => (p.s k)
local notation "Z" => (p.Z k)
local notation "π" => (probability p M)
local notation "G" => (gain p M w θ d)
local notation "C" => (load p M w θ)

include h

private theorem k_pos : 0 < k := by
  have hg := (Parameters.trial_bounds p h.params h.large).g_pos
  have := h.large
  omega

private theorem k_pos_real : 0 < (k : ℝ) := by exact_mod_cast (k_pos h)
private theorem Z_pos : 0 < Z := zero_lt_one.trans_le (Parameters.trial_bounds p h.params h.large).one_le_Z
private theorem s_pos : 0 < s := div_pos (Parameters.ell_pos h.params) (k_pos_real h)
private theorem w_nonneg (i : Fin k) : 0 ≤ w i := h.weights.1.le.trans (h.weights.2.2 i).1

private theorem weights_scale (i : Fin k) : (1/2 : ℝ) ≤ (k : ℝ)*w i ∧ w i ≤ 2/(k : ℝ) := by
  have hupper : a*(k : ℝ) ≤ 1 := by
    calc
      _ = ∑ _i : Fin k, a := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j, w j := Finset.sum_le_sum fun j _ => (h.weights.2.2 j).1
      _ = _ := h.weights.2.1
  have hlower : 1 ≤ 2*a*(k : ℝ) := by
    calc
      _ = ∑ j, w j := h.weights.2.1.symm
      _ ≤ ∑ _j : Fin k, 2*a := Finset.sum_le_sum fun j _ => (h.weights.2.2 j).2
      _ = _ := by simp [nsmul_eq_mul]; ring
  constructor
  · have hi := mul_le_mul_of_nonneg_left (h.weights.2.2 i).1 (k_pos_real h).le
    linarith
  · apply (le_div_iff₀ (k_pos_real h)).2
    have hi := mul_le_mul_of_nonneg_right (h.weights.2.2 i).2 (k_pos_real h).le
    linarith

private theorem mean_nonneg (j : Fin (p.cells k)) : 0 ≤ M.mean j :=
  div_nonneg (Finset.sum_nonneg fun i _ => M.nonneg i j) (k_pos_real h).le

private theorem cap_pos (j : Fin (p.cells k)) : 0 < H j := by
  have hm := mean_nonneg h j
  have hs := s_pos h
  have hd := delta_pos
  unfold goodsCap
  positivity

private theorem threshold_nonneg (j : Fin (p.cells k)) : 0 ≤ θ j :=
  (h.baseline j).1.trans (h.baseline j).2

/-- Counting weak predecessors bounds the threshold, even if the selected
value has ties. -/
theorem threshold_le_half_cap (j : Fin (p.cells k)) : θ j ≤ H j/2 := by
  let S := Finset.univ.filter fun i => θ j ≤ M.mass i j
  have hcard : δ*(k : ℝ) ≤ (S.card : ℝ) := (h.threshold j).1
  have hmass : δ*(k : ℝ)*θ j ≤ ∑ i, M.mass i j := by
    calc
      _ ≤ (S.card : ℝ)*θ j := mul_le_mul_of_nonneg_right hcard (threshold_nonneg h j)
      _ = ∑ _i ∈ S, θ j := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, M.mass i j := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => M.nonneg i j
  have hθ : θ j ≤ M.mean j/δ := by
    apply (le_div_iff₀ delta_pos).2
    apply (le_div_iff₀ (k_pos_real h)).2
    linarith
  calc
    _ ≤ M.mean j/δ := hθ
    _ ≤ (M.mean j+s)/δ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (s_pos h).le) delta_pos.le
    _ = _ := by unfold goodsCap; ring

private theorem measured_pos (i : Fin k) (j : Fin (p.cells k)) (hi : θ j < M.mass i j) :
    0 < e i j := lt_min ((threshold_nonneg h j).trans_lt hi) (cap_pos h j)

private theorem cap_ge_s (j : Fin (p.cells k)) : s ≤ H j := by
  have hs := s_pos h
  have hδ₂ : δ ≤ 2 := by norm_num [δ,K]
  have hprod := mul_le_mul_of_nonneg_left hδ₂ hs.le
  have hm := mean_nonneg h j
  unfold goodsCap
  apply (le_div_iff₀ delta_pos).2
  linarith

theorem probability_floor (i : Fin k) (j : Fin (p.cells k)) :
    p.ell/(2*k) ≤ π i j := by
  have hs := s_pos h
  have hZ := (Parameters.trial_bounds p h.params h.large).Z_le_two
  calc
    _ = s/2 := by unfold RoundParameters.s; rw [div_div, mul_comm]
    _ ≤ s/Z := div_le_div_of_nonneg_left hs.le (Z_pos h) hZ
    _ ≤ π i j := div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (M.nonneg i j)) (Z_pos h).le

private theorem numerator_gain_lower (i : Fin k) (j : Fin (p.cells k))
    (hi : θ j < M.mass i j) : (M.mass i j-θ j)/2 ≤ M.mass i j*(1-d j/e i j) := by
  have hm := (threshold_nonneg h j).trans_lt hi
  by_cases hc : M.mass i j ≤ H j
  · have he : e i j = M.mass i j := min_eq_left hc
    rw [he]
    have heq : M.mass i j*(1-d j/M.mass i j) = M.mass i j-d j := by
      field_simp [hm.ne']
    rw [heq]
    linarith [(h.baseline j).2]
  · have he : e i j = H j := min_eq_right (le_of_not_ge hc)
    rw [he]
    have hd : d j/H j ≤ 1/2 := by
      apply (div_le_iff₀ (cap_pos h j)).2
      linarith [(h.baseline j).2, threshold_le_half_cap h j]
    calc
      _ ≤ M.mass i j*(1-1/2) := by linarith [threshold_nonneg h j]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hd 1) hm.le

private theorem weighted_gain_eq (i : Fin k) (j : Fin (p.cells k)) (hi : θ j < M.mass i j) :
    π i j * G i j = ((k : ℝ)*w i/(2*Z))*(M.mass i j*(1-d j/e i j)) := by
  have hm : 0 < M.mass i j+s := add_pos_of_nonneg_of_pos (M.nonneg i j) (s_pos h)
  simp only [gain, ite_eq_left hi, shiftGain, goodsCharge, goodsAmount, probability]
  field_simp [hm.ne', (Z_pos h).ne', (measured_pos h i j hi).ne']

/-- The smoothed cell law cancels the denominator in the offered amount. -/
theorem expected_gain_ge (i : Fin k) :
    Thresholds.excess .cake M θ i/16 ≤ ∑ j, π i j*G i j := by
  let L (j : Fin (p.cells k)) := max 0 (M.mass i j-θ j)
  have hsum : Thresholds.excess .cake M θ i/16 = ∑ j, L j/16 := by
    simp only [Thresholds.excess, Thresholds.better, L, div_eq_mul_inv, Finset.sum_mul]
  rw [hsum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hi : θ j < M.mass i j
  · have hlow := (weights_scale h i).1
    have hZ := (Parameters.trial_bounds p h.params h.large).Z_le_two
    have hfactor : (1/16 : ℝ) ≤ (k : ℝ)*w i/(4*Z) := by
      apply (le_div_iff₀ (by have := Z_pos h; positivity : 0 < 4*Z)).2
      linarith
    have hwt : 0 ≤ (k : ℝ)*w i/(2*Z) := by
      have := Z_pos h
      have := w_nonneg h i
      positivity
    rw [weighted_gain_eq h i j hi]
    have hdiff : 0 ≤ M.mass i j-θ j := sub_nonneg.mpr hi.le
    calc
      _ = (1/16)*(M.mass i j-θ j) := by simp only [L, max_eq_right hdiff]; ring
      _ ≤ ((k : ℝ)*w i/(4*Z))*(M.mass i j-θ j) := mul_le_mul_of_nonneg_right hfactor hdiff
      _ = ((k : ℝ)*w i/(2*Z))*((M.mass i j-θ j)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (numerator_gain_lower h i j hi) hwt
  · simp [L, max_eq_left (sub_nonpos.mpr (le_of_not_gt hi)), gain, hi]


private theorem amount_bounds (i : Fin k) (j : Fin (p.cells k)) :
    0 ≤ goodsAmount p M w i j ∧ goodsAmount p M w i j ≤ w i/2 := by
  have hs := s_pos h
  have hm := M.nonneg i j
  have hw := w_nonneg h i
  have hd : 0 < 2*(M.mass i j+s) := by positivity
  refine ⟨div_nonneg (mul_nonneg hw hm) hd.le, (div_le_iff₀ hd).2 ?_⟩
  nlinarith [mul_nonneg hw hs.le]

private theorem active_charge_le (i : Fin k) (j : Fin (p.cells k))
    (hi : θ j < M.mass i j) : goodsCharge p M w i j ≤ w i/(2*s) := by
  have hs := s_pos h
  have hw := w_nonneg h i
  have hm := (threshold_nonneg h j).trans_lt hi
  by_cases hmH : M.mass i j ≤ H j
  · have he : e i j = M.mass i j := min_eq_left hmH
    have heq : goodsCharge p M w i j = w i / (2*(M.mass i j+s)) := by
      rw [goodsCharge,he,goodsAmount]
      have hd : 0 < M.mass i j+s := by positivity
      field_simp [hm.ne', hd.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left hw (by positivity) (by linarith)
  · have he : e i j = H j := min_eq_right (le_of_not_ge hmH)
    rw [goodsCharge, he]
    calc
      _ ≤ (w i/2)/H j := div_le_div_of_nonneg_right (amount_bounds h i j).2 (cap_pos h j).le
      _ ≤ (w i/2)/s := div_le_div_of_nonneg_left (by positivity) hs (cap_ge_s h j)
      _ = _ := by rw [div_div]

/-- An individual load is bounded by a quarter of the cell charge allowance. -/
theorem gain_load_bounds (i : Fin k) (j : Fin (p.cells k)) :
    0 ≤ G i j ∧ 0 ≤ C i j ∧ C i j ≤ p.γ/4 := by
  have hγ := h.params.gamma_pos
  by_cases hi : θ j < M.mass i j
  · have hpig : 0 ≤ π i j*G i j := by
      rw [weighted_gain_eq h i j hi]
      have hZ := Z_pos h
      have hw := w_nonneg h i
      exact mul_nonneg (by positivity) ((by linarith : 0 ≤ (M.mass i j-θ j)/2).trans
        (numerator_gain_lower h i j hi))
    have hprob : 0 < π i j := div_pos (add_pos_of_nonneg_of_pos (M.nonneg i j) (s_pos h)) (Z_pos h)
    have hg : 0 ≤ G i j := by
      by_contra! hneg
      exact (not_lt_of_ge hpig) (mul_neg_of_pos_of_neg hprob hneg)
    have hload : C i j ≤ 1/p.ell := by
      rw [load, ite_eq_left hi]
      calc
        _ ≤ w i/(2*s) := active_charge_le h i j hi
        _ ≤ (2/(k : ℝ))/(2*s) := div_le_div_of_nonneg_right (weights_scale h i).2
          (by have := s_pos h; positivity)
        _ = _ := by
          have he := Parameters.ell_pos h.params
          unfold RoundParameters.s
          field_simp [(k_pos_real h).ne', he.ne']
    have hc : 0 ≤ C i j := by
      rw [load, ite_eq_left hi]
      exact div_nonneg (amount_bounds h i j).1 (measured_pos h i j hi).le
    exact ⟨hg,hc,hload.trans (Parameters.inverse_ell_le h.params)⟩
  · simp only [gain, load, ite_eq_right hi, le_refl, true_and]
    positivity

private def ratio (i : Fin k) (j : Fin (p.cells k)) : ℝ :=
  if θ j < M.mass i j then M.mass i j/e i j else 0

private theorem ratio_nonneg (i : Fin k) (j : Fin (p.cells k)) : 0 ≤ ratio (M := M) (θ := θ) i j := by
  unfold ratio
  split
  · exact div_nonneg (M.nonneg i j) (measured_pos h i j ‹_›).le
  · exact le_rfl

private theorem weighted_load_eq (i : Fin k) (j : Fin (p.cells k)) :
    π i j*C i j = (w i/(2*Z))*ratio (M := M) (θ := θ) i j := by
  by_cases hi : θ j < M.mass i j
  · have hm : 0 < M.mass i j+s := add_pos_of_nonneg_of_pos (M.nonneg i j) (s_pos h)
    simp only [load, ite_eq_left hi, goodsCharge, goodsAmount, probability, ratio]
    field_simp [hm.ne', (Z_pos h).ne', (measured_pos h i j hi).ne']
  · simp [load, ratio, hi]

private theorem ratio_sum_le (j : Fin (p.cells k)) (U : Finset (Fin k)) :
    (∑ i ∈ U, ratio (M := M) (θ := θ) i j) ≤ 3*δ*k/2 := by
  let S := Finset.univ.filter fun i => θ j < M.mass i j
  have hS : (S.card : ℝ) < δ*k := (h.threshold j).2
  have hpoint (i : Fin k) : ratio (M := M) (θ := θ) i j ≤
      (if θ j < M.mass i j then (1 : ℝ) else 0) + M.mass i j/H j := by
    have hmH : 0 ≤ M.mass i j/H j := div_nonneg (M.nonneg i j) (cap_pos h j).le
    by_cases he : θ j < M.mass i j
    · rw [ratio, ite_eq_left he, ite_eq_left he, cappedGoods]
      by_cases hcap : M.mass i j ≤ H j
      · rw [min_eq_left hcap, div_self ((threshold_nonneg h j).trans_lt he).ne']
        linarith
      · rw [min_eq_right (le_of_not_ge hcap)]
        linarith
    · simp only [ratio, ite_eq_right he, zero_add]
      exact hmH
  have hcount : (∑ i : Fin k, if θ j < M.mass i j then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [S, nsmul_eq_mul]
  have hmass : (∑ i, M.mass i j/H j) = (k : ℝ)*M.mean j/H j := by
    have he : (k : ℝ)*M.mean j = ∑ i, M.mass i j := by
      unfold MassTable.mean
      rw [mul_comm, div_mul_cancel₀ _ (k_pos_real h).ne']
    simp only [div_eq_mul_inv, ← Finset.sum_mul, he]
  have hmean : (k : ℝ)*M.mean j/H j ≤ δ*k/2 := by
    apply (div_le_iff₀ (cap_pos h j)).2
    calc
      _ ≤ (k : ℝ)*(M.mean j+s) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (s_pos h).le) (k_pos_real h).le
      _ = _ := by unfold goodsCap; field_simp [delta_pos.ne']
  calc
    _ ≤ ∑ i, ratio (M := M) (θ := θ) i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun i _ _ => ratio_nonneg h i j
    _ ≤ ∑ i : Fin k, ((if θ j < M.mass i j then (1 : ℝ) else 0) + M.mass i j/H j) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = (S.card : ℝ) + (k : ℝ)*M.mean j/H j := by
      rw [Finset.sum_add_distrib, hcount, hmass]
    _ ≤ _ := by linarith

/-- The sum of expected loads over any subset of other agents. -/
theorem others_mean_le (j : Fin (p.cells k)) (U : Finset (Fin k)) :
    (∑ i ∈ U, K*p.γ*π i j*C i j) ≤ 3*K*p.γ*δ/2 := by
  have hkR := k_pos_real h
  have hγ := h.params.gamma_pos
  have hK := K_pos
  have hz := (Parameters.trial_bounds p h.params h.large).one_le_Z
  have hfactor (i : Fin k) : w i/(2*Z) ≤ 1/(k : ℝ) := by
    calc
      _ ≤ (2/(k : ℝ))/(2*Z) := div_le_div_of_nonneg_right (weights_scale h i).2 (by positivity)
      _ ≤ (2/(k : ℝ))/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  have hbound (i : Fin k) : K*p.γ*π i j*C i j ≤
      (K*p.γ/(k : ℝ))*ratio (M := M) (θ := θ) i j := by
    rw [mul_assoc (K*p.γ), weighted_load_eq h i j]
    have hh := mul_le_mul_of_nonneg_right (hfactor i) (ratio_nonneg h i j)
    calc
      _ ≤ (K*p.γ)*((1/(k : ℝ))*ratio (M := M) (θ := θ) i j) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ U, (K*p.γ/(k : ℝ))*ratio (M := M) (θ := θ) i j :=
      Finset.sum_le_sum fun i _ => hbound i
    _ = (K*p.γ/(k : ℝ))*∑ i ∈ U, ratio (M := M) (θ := θ) i j := (Finset.mul_sum ..).symm
    _ ≤ (K*p.γ/(k : ℝ))*(3*δ*k/2) := mul_le_mul_of_nonneg_left (ratio_sum_le h j U) (by positivity)
    _ = _ := by field_simp [hkR.ne']

end Finite

/-- Conditional Markov in intersection form, valid even if `μ E = 0`. -/
theorem discard_of_restricted_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : RoundParameters) (hp : p.Valid) (E : Set Ω) (hE : MeasurableSet E)
    (Y : Ω → ℝ) (own : ℝ) (hown : own ≤ p.γ/4)
    (hY : Integrable Y (μ.restrict E)) (hn : ∀ ω, 0 ≤ Y ω)
    (hmean : (∫ ω in E, Y ω ∂μ) ≤ (3*K*p.γ*δ/2)*μ.real E) :
    μ (E ∩ {ω | p.γ/2 < own + Y ω}) ≤ ENNReal.ofReal (6*K*δ)*μ E := by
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
  have hreal : ν.real T ≤ (6*K*δ)*μ.real E := by
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < p.γ/4)).mp
    calc
      _ ≤ (3*K*p.γ*δ/2)*μ.real E := hmk.trans hmean
      _ = _ := by ring
  have hnE : 0 ≤ (6*K*δ) := by have := K_pos; have := delta_pos; positivity
  calc
    _ = ν {ω | p.γ/2 < own + Y ω} := by
      dsimp [ν]
      rw [Measure.restrict_apply' hE, inter_comm]
    _ ≤ ν T := measure_mono hsub
    _ = ENNReal.ofReal (ν.real T) := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    _ ≤ ENNReal.ofReal ((6*K*δ)*μ.real E) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by rw [ENNReal.ofReal_mul hnE, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- Pure hypotheses for the finite retained-gain calculation. -/
theorem goods_gain_bounds {k : ℕ} (p : RoundParameters) (hp : p.Valid) (hk : 2*p.g ≤ k)
    (M : MassTable k (p.cells k)) (w : Amounts k) (a : ℝ) (hw : WeightsValid w a)
    (θ d : Fin (p.cells k) → ℝ) (hθ : Thresholds.Threshold .cake M θ)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ θ j) :
    (∀ j, θ j ≤ goodsCap p M j/2) ∧
    (∀ i j, p.ell/(2*k) ≤ probability p M i j) ∧
    (∀ i j, 0 ≤ gain p M w θ d i j ∧ 0 ≤ load p M w θ i j ∧ load p M w θ i j ≤ p.γ/4) ∧
    (∀ i, Thresholds.excess .cake M θ i/16 ≤ ∑ j, probability p M i j*gain p M w θ d i j) ∧
    ∀ (j : Fin (p.cells k)) (U : Finset (Fin k)),
      (∑ i ∈ U, K*p.γ*probability p M i j*load p M w θ i j) ≤ 3*K*p.γ*δ/2 := by
  let h : Setup p M w a θ d := ⟨hp,hk,hw,hθ,hd⟩
  exact ⟨threshold_le_half_cap h,probability_floor h,gain_load_bounds h,expected_gain_ge h,
    others_mean_le h⟩

section Reduced

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {b : ℕ}
variable [MeasurableSpace (Option (Fin b))] [MeasurableSingletonClass (Option (Fin b))]

def otherLoad (draw : ι → Ω → Option (Fin b)) (charge : ι → Fin b → ℝ)
    (i : ι) (j : Fin b) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.univ.erase i, (RetainedGain.fiber (draw l) j).indicator (fun _ => charge l j) ω

def discarded (γ : ℝ) (draw : ι → Ω → Option (Fin b)) (charge : ι → Fin b → ℝ)
    (i : ι) : Set Ω :=
  ⋃ j, RetainedGain.fiber (draw i) j ∩ {ω | γ/2 < charge i j + otherLoad draw charge i j ω}

omit [Fintype ι] [DecidableEq ι] in
private theorem fiber_measurable (draw : ι → Ω → Option (Fin b)) (hm : ∀ i, Measurable (draw i))
    (i : ι) (j : Fin b) : MeasurableSet (RetainedGain.fiber (draw i) j) :=
  hm i (measurableSet_singleton (some j))

theorem discarded_measurable (γ : ℝ) (draw : ι → Ω → Option (Fin b)) (charge : ι → Fin b → ℝ)
    (hm : ∀ i, Measurable (draw i)) (i : ι) : MeasurableSet (discarded γ draw charge i) := by
  apply MeasurableSet.iUnion
  intro j
  have hload : Measurable (otherLoad draw charge i j) :=
    Finset.measurable_sum _ fun l _ => measurable_const.indicator (fiber_measurable draw hm l j)
  exact (fiber_measurable draw hm i j).inter (measurableSet_lt measurable_const
    (measurable_const.add hload))

omit [MeasurableSpace Ω] [MeasurableSpace (Option (Fin b))]
  [MeasurableSingletonClass (Option (Fin b))] in
private theorem fiber_inter_discarded (γ : ℝ) (draw : ι → Ω → Option (Fin b))
    (charge : ι → Fin b → ℝ) (i : ι) (j : Fin b) :
    RetainedGain.fiber (draw i) j ∩ discarded γ draw charge i =
      RetainedGain.fiber (draw i) j ∩ {ω | γ/2 < charge i j + otherLoad draw charge i j ω} := by
  ext ω
  constructor
  · rintro ⟨hf,hd⟩
    obtain ⟨l,hl,ht⟩ := Set.mem_iUnion.mp hd
    have hjl : j = l := Option.some.inj (hf.symm.trans hl)
    subst l
    exact ⟨hf,ht⟩
  · rintro ⟨hf,ht⟩
    exact ⟨hf,Set.mem_iUnion.mpr ⟨j,hf,ht⟩⟩

end Reduced

/-- Conditional discard bound for an arbitrary injectively indexed pool of
unlisted agents. Independence is used only on the reduced option draws, not
on the resulting discard events. -/
theorem goods_discard_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {p : RoundParameters}
    [MeasurableSpace (Option (Fin (p.cells k)))]
    [MeasurableSingletonClass (Option (Fin (p.cells k)))]
    {M : MassTable k (p.cells k)} {w : Amounts k} {a : ℝ} {θ d : Fin (p.cells k) → ℝ}
    (h : Setup p M w a θ d) (agent : ι ↪ Fin k) (draw : ι → Ω → Option (Fin (p.cells k)))
    (hm : ∀ i, Measurable (draw i)) (hi : ProbabilityTheory.iIndepFun draw μ)
    (hlaw : ∀ i j, μ (RetainedGain.fiber (draw i) j) =
      ENNReal.ofReal (K*p.γ*probability p M (agent i) j)) (i : ι) (j : Fin (p.cells k)) :
    let c (l : ι) (t : Fin (p.cells k)) := load p M w θ (agent l) t
    let E := RetainedGain.fiber (draw i) j
    μ (E ∩ discarded p.γ draw c i) ≤ ENNReal.ofReal (6*K*δ)*μ E := by
  let c (l : ι) (t : Fin (p.cells k)) := load p M w θ (agent l) t
  let E := RetainedGain.fiber (draw i) j
  let U := Finset.univ.erase i
  let Y := otherLoad draw c i j
  have hE : MeasurableSet E := fiber_measurable draw hm i j
  have htermInt (l : ι) : Integrable
      ((RetainedGain.fiber (draw l) j).indicator (fun _ => c l j)) (μ.restrict E) :=
    (integrable_const _).indicator (fiber_measurable draw hm l j)
  have hY : Integrable Y (μ.restrict E) := integrable_finsetSum _ fun l _ => htermInt l
  have hn (ω : Ω) : 0 ≤ Y ω := by
    apply Finset.sum_nonneg
    intro l _
    apply Set.indicator_nonneg
    intro _ _
    exact (gain_load_bounds h (agent l) j).2.1
  have hterm (l : ι) (hl : l ∈ U) :
      (∫ ω in E, (RetainedGain.fiber (draw l) j).indicator (fun _ => c l j) ω ∂μ) =
        μ.real E * (K*p.γ*probability p M (agent l) j * c l j) := by
    have hne : l ≠ i := (Finset.mem_erase.mp hl).1
    have hf : μ (RetainedGain.fiber (draw l) j ∩ E) =
        μ (RetainedGain.fiber (draw l) j)*μ E :=
      (hi.indepFun hne).measure_inter_preimage_eq_mul {some j} {some j}
        (measurableSet_singleton _) (measurableSet_singleton _)
    have hprob : 0 ≤ probability p M (agent l) j :=
      div_nonneg (add_nonneg (M.nonneg (agent l) j) (s_pos h).le) (Z_pos h).le
    have hrate : 0 ≤ K*p.γ := mul_nonneg K_pos.le h.params.gamma_pos.le
    rw [integral_indicator_const _ (fiber_measurable draw hm l j), smul_eq_mul,
      measureReal_def, Measure.restrict_apply' hE, hf, hlaw l j, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hrate hprob)]
    change (K*p.γ*probability p M (agent l) j)*μ.real E*c l j = _
    ring
  have hB := others_mean_le h j (U.map agent)
  rw [Finset.sum_map] at hB
  have hmean : (∫ ω in E, Y ω ∂μ) ≤ (3*K*p.γ*δ/2)*μ.real E := by
    change (∫ ω in E, ∑ l ∈ U, (RetainedGain.fiber (draw l) j).indicator (fun _ => c l j) ω ∂μ) ≤ _
    rw [integral_finsetSum _ (fun l _ => htermInt l)]
    calc
      _ = ∑ l ∈ U, μ.real E * (K*p.γ*probability p M (agent l) j*c l j) :=
        Finset.sum_congr rfl hterm
      _ = μ.real E * ∑ l ∈ U, K*p.γ*probability p M (agent l) j*c l j :=
        (Finset.mul_sum ..).symm
      _ ≤ μ.real E * (3*K*p.γ*δ/2) := mul_le_mul_of_nonneg_left hB ENNReal.toReal_nonneg
      _ = _ := mul_comm _ _
  change μ (E ∩ discarded p.γ draw c i) ≤ _
  rw [fiber_inter_discarded]
  exact discard_of_restricted_mean μ p h.params E hE Y (c i j)
    (gain_load_bounds h (agent i) j).2.2 hY hn hmean

open Classical in
/-- Instantiate the audited retained-gain bound from the frozen goods table
and the independent reduced draw law. -/
theorem goods_retained_gain_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {p : RoundParameters}
    [MeasurableSpace (Option (Fin (p.cells k)))]
    [MeasurableSingletonClass (Option (Fin (p.cells k)))]
    {M : MassTable k (p.cells k)} {w : Amounts k} {a : ℝ} {θ d : Fin (p.cells k) → ℝ}
    (h : Setup p M w a θ d) (agent : ι ↪ Fin k) (draw : ι → Ω → Option (Fin (p.cells k)))
    (hm : ∀ i, Measurable (draw i)) (hi : ProbabilityTheory.iIndepFun draw μ)
    (hlaw : ∀ i j, μ (RetainedGain.fiber (draw i) j) =
      ENNReal.ofReal (K*p.γ*probability p M (agent i) j)) (L : ℝ) (hL : 0 < L)
    (hex : (k : ℝ)/20 ≤ ((Finset.univ.filter fun i =>
      L ≤ Thresholds.excess .cake M θ (agent i)).card : ℝ)) :
    let c (i : ι) := load p M w θ (agent i)
    let g (i : ι) := gain p M w θ d (agent i)
    μ {ω | (∑ i, if ω ∈ discarded p.γ draw c i then 0 else (draw i ω).elim 0 (g i)) <
      K*p.γ*k*L/1280} ≤ ENNReal.ofReal (1280/(K*p.γ*p.ell) + 24*K*δ) := by
  let c (i : ι) := load p M w θ (agent i)
  let g (i : ι) := gain p M w θ d (agent i)
  let π (i : ι) := probability p M (agent i)
  have hmean : (k : ℝ)/20 ≤ ((Finset.univ.filter fun i => L/16 ≤ ∑ j, π i j*g i j).card : ℝ) := by
    have hsub : (Finset.univ.filter fun i => L ≤ Thresholds.excess .cake M θ (agent i)) ⊆
        (Finset.univ.filter fun i => L/16 ≤ ∑ j, π i j*g i j) := by
      intro i hi'
      have hhi := (Finset.mem_filter.mp hi').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (div_le_div_of_nonneg_right hhi (by norm_num)).trans (expected_gain_ge h (agent i))⟩
    exact hex.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hb := RetainedGain.retained_gain_bound μ k (K*p.γ) p.ell L (6*K*δ)
    (k_pos h) (mul_pos K_pos h.params.gamma_pos) (Parameters.ell_pos h.params) hL
    (by have := K_pos; have := delta_pos; positivity) draw g (discarded p.γ draw c) π hm
    (discarded_measurable _ _ _ hm) hi (fun i j => (gain_load_bounds h (agent i) j).1)
    (fun i j => ⟨probability_floor h (agent i) j, hlaw i j⟩) hmean
    (fun i j _ => goods_discard_bound μ h agent draw hm hi hlaw i j)
  simpa only [show (4 : ℝ)*(6*K*δ) = 24*K*δ by ring] using hb

end RandomizedProportionalCake.Upper.GoodsGainLaw
