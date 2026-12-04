import Voting.ParticipatoryBudgeting.HarmonicRule
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-! Ordinary harmonic entropy for positive-cost committees with weighted utilities.
The integer reciprocal telescoping identity adapts MIT-licensed ABCVotingLean (Dominik
Peters), revision 1cdea847e12f50c9905b045649ada808263fc8ea. -/

namespace AdditamentPB

open Finset Filter
open scoped Topology

variable {ι : Type*} [DecidableEq ι] {W : Finset ι} {u p : ι → ℝ}

private lemma reciprocal_difference_sum (T d N : ℕ) :
    (∑ n ∈ range N, (1 / ((n + T : ℕ) + 1 : ℝ) -
      1 / ((n + T + d : ℕ) + 1 : ℝ))) =
    (∑ a ∈ range d, 1 / ((a + T : ℕ) + 1 : ℝ)) -
      ∑ a ∈ range d, 1 / ((N + a + T : ℕ) + 1 : ℝ) := by
  let g (n : ℕ) : ℝ := 1 / ((n + T : ℕ) + 1 : ℝ)
  have h1 := sum_range_add g N d
  have h2 := sum_range_add g d N
  rw [Nat.add_comm d N] at h2
  simp only [g] at h1 h2
  simp only [sum_sub_distrib]
  simp_rw [show ∀ n, n + T + d = d + n + T by omega]
  linarith

/-- The reciprocal differences telescope to a finite shifted harmonic sum. -/
lemma hasSum_reciprocal_difference (T d : ℕ) :
    HasSum (fun n : ℕ => 1 / ((n + T : ℕ) + 1 : ℝ) -
      1 / ((n + T + d : ℕ) + 1 : ℝ))
      (∑ a ∈ range d, 1 / ((a + T : ℕ) + 1 : ℝ)) := by
  have hn (n : ℕ) : 0 ≤ 1 / ((n + T : ℕ) + 1 : ℝ) -
      1 / ((n + T + d : ℕ) + 1 : ℝ) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    norm_cast
    omega
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).mpr
  simp_rw [reciprocal_difference_sum]
  have hz : Tendsto (fun N : ℕ =>
      ∑ a ∈ range d, 1 / ((N + a + T : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
    have hterm (a : ℕ) : Tendsto
        (fun N : ℕ => 1 / ((N + a + T : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.add_assoc] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat (a + T))
    simpa using tendsto_finsetSum (range d) (fun a _ => hterm a)
  simpa using tendsto_const_nhds.sub hz

/-- The tail of the Basel series after terms zero and one. -/
theorem hasSum_shifted_reciprocal_sq :
    HasSum (fun k : ℕ => 1 / ((k : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have hsum := hasSum_zeta_two
  have hshift := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 2).2
    hsum.summable
  have ht := hsum.summable.sum_add_tsum_nat_add 2
  rw [hsum.tsum_eq] at ht
  norm_num [sum_range_succ, Nat.cast_add] at ht
  have hm : Summable (fun k : ℕ => 1 / ((k : ℝ) + 2) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hshift
  rw [show Real.pi ^ 2 / 6 - 1 = ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ 2 by simp only [one_div]; linarith]
  exact hm.hasSum

private theorem reciprocal_diff_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ 1 / t - 1 / (t + x) :=
  sub_nonneg.mpr (one_div_le_one_div_of_le ht (le_add_of_nonneg_right hx))

private theorem reciprocal_diff_le {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    1 / t - 1 / (t + x) ≤ x * (1 / t ^ 2) := by
  have htx : 0 < t + x := add_pos_of_pos_of_nonneg ht hx
  rw [show 1 / t - 1 / (t + x) = x / (t * (t + x)) by
    field_simp [ht.ne', htx.ne']
    ring, mul_one_div]
  exact div_le_div_of_nonneg_left hx (sq_pos_of_pos ht)
    (by nlinarith [mul_nonneg ht.le hx])

theorem summable_harmonicExtension {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + x)) := by
  have hb : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2
        hasSum_zeta_two.summable
  exact Summable.of_nonneg_of_le
    (fun k => reciprocal_diff_nonneg (by positivity : 0 < (k : ℝ) + 1) hx)
    (fun k => reciprocal_diff_le (by positivity : 0 < (k : ℝ) + 1) hx) (hb.mul_left x)

theorem entropyConstant_pos : 0 < entropyConstant := by
  rw [entropyConstant]
  exact div_pos (by norm_num) (by nlinarith [Real.pi_gt_three, Real.pi_pos])

theorem one_half_lt_entropyConstant : (1 / 2 : ℝ) < entropyConstant := by
  rw [entropyConstant]
  have hden : 0 < Real.pi ^ 2 - 6 := by nlinarith [Real.pi_gt_three, Real.pi_pos]
  apply (lt_div_iff₀ hden).mpr
  nlinarith [Real.pi_lt_d2, Real.pi_pos, sq_nonneg (Real.pi - 3)]

private theorem harmonicTerm_bounds (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    (k : ℕ) :
    0 ≤ 1 / ((k : ℝ) + 1) - residual W u p k ∧
      1 / ((k : ℝ) + 1) - residual W u p k ≤
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + ∑ c ∈ W, u c) := by
  have h := clipRate_bounds hu hp (t := 1 + (k : ℝ)) (by positivity)
  simp only [add_comm 1 (k : ℝ)] at h
  unfold residual
  rw [add_comm 1 (k : ℝ)]
  exact ⟨sub_nonneg.mpr h.2, sub_le_sub_left h.1 _⟩

theorem summable_harmonicUtility (hu : ∀ c ∈ W, 0 ≤ u c)
    (hp : ∀ c ∈ W, 0 ≤ p c) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) - residual W u p k) := by
  exact Summable.of_nonneg_of_le (fun k => (harmonicTerm_bounds hu hp k).1)
    (fun k => (harmonicTerm_bounds hu hp k).2) (summable_harmonicExtension (sum_nonneg hu))

theorem harmonicUtility_le (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c) :
    harmonicUtility W u p ≤ harmonicExtension (∑ c ∈ W, u c) := by
  exact Summable.tsum_le_tsum (fun k => (harmonicTerm_bounds hu hp k).2)
    (summable_harmonicUtility hu hp) (summable_harmonicExtension (sum_nonneg hu))

/-- A payment row with uniform money per unit of utility achieves the harmonic upper bound. -/
theorem harmonicUtility_eq_of_saturated (hu : ∀ c ∈ W, 0 ≤ u c)
    (hp : ∀ c ∈ W, p c = u c / (1 + ∑ d ∈ W, u d)) :
    harmonicUtility W u p = harmonicExtension (∑ c ∈ W, u c) := by
  let U := ∑ c ∈ W, u c
  unfold harmonicUtility harmonicExtension
  congr 1
  funext k
  apply congrArg (fun r => 1 / ((k : ℝ) + 1) - r)
  apply clipRate_eq_of_load hu (by positivity : 0 < 1 + (k : ℝ))
  have hU : 0 ≤ U := sum_nonneg hu
  have hr : 0 < (k : ℝ) + 1 + U := by positivity
  have hmin (c) (hc : c ∈ W) :
      min (p c) (u c * (1 / ((k : ℝ) + 1 + U))) =
        u c * (1 / ((k : ℝ) + 1 + U)) := by
    apply min_eq_right
    rw [hp c hc]
    have hden : 0 < 1 + U := by positivity
    have hle : 1 + U ≤ (k : ℝ) + 1 + U := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hden hle) (hu c hc)
  rw [clipLoad, sum_congr rfl hmin, ← sum_mul, ← add_mul, mul_one_div]
  change (1 + (k : ℝ) + U) / ((k : ℝ) + 1 + U) = 1
  rw [add_comm 1 (k : ℝ), div_self hr.ne']

theorem harmonicUtility_continuous (hu : ∀ c ∈ W, 0 ≤ u c) :
    ContinuousOn (harmonicUtility W u) {p | ∀ c ∈ W, 0 ≤ p c} := by
  apply continuousOn_tsum
    (u := fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + ∑ c ∈ W, u c))
  · intro k
    exact (continuous_const.sub (clipRate_continuous_amounts hu
      (t := 1 + (k : ℝ)) (by positivity))).continuousOn
  · exact summable_harmonicExtension (sum_nonneg hu)
  · intro k p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (harmonicTerm_bounds hu hp k).1]
    exact (harmonicTerm_bounds hu hp k).2

private theorem clipRate_convex_amounts (_hu : ∀ c ∈ W, 0 ≤ u c)
    {t : ℝ} (_ht : 0 < t) :
    ConvexOn ℝ Set.univ (fun p : ι → ℝ => clipRate W u p t) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ r _ a b ha hb hab
  let ratio := fun (amounts : ι → ℝ) (J : Finset ι) =>
    (1 - ∑ c ∈ W \ J, amounts c) / (t + ∑ c ∈ J, u c)
  obtain ⟨J, hJ, heq⟩ := exists_mem_eq_sup'
    (s := W.powerset) ⟨∅, mem_powerset.mpr (empty_subset W)⟩ (ratio (a • p + b • r))
  change clipRate W u (a • p + b • r) t ≤ a * clipRate W u p t + b * clipRate W u r t
  rw [show clipRate W u (a • p + b • r) t = ratio (a • p + b • r) J from heq]
  calc
    ratio (a • p + b • r) J = a * ratio p J + b * ratio r J := by
      unfold ratio
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      congr 1
      linear_combination -(hab)
    _ ≤ a * clipRate W u p t + b * clipRate W u r t :=
      add_le_add (mul_le_mul_of_nonneg_left (le_sup' (ratio p) hJ) ha)
        (mul_le_mul_of_nonneg_left (le_sup' (ratio r) hJ) hb)

theorem harmonicUtility_concave (hu : ∀ c ∈ W, 0 ≤ u c) :
    ConcaveOn ℝ {p | ∀ c ∈ W, 0 ≤ p c} (harmonicUtility W u) := by
  have hset : Convex ℝ {p : ι → ℝ | ∀ c ∈ W, 0 ≤ p c} := by
    intro p hp r hr a b ha hb _
    exact fun c hc => add_nonneg (mul_nonneg ha (hp c hc)) (mul_nonneg hb (hr c hc))
  refine ⟨hset, ?_⟩
  intro p hp r hr a b ha hb hab
  let term := fun (p : ι → ℝ) (k : ℕ) => 1 / ((k : ℝ) + 1) - residual W u p k
  have hs₁ : Summable (fun k => a * term p k) := (summable_harmonicUtility hu hp).mul_left a
  have hs₂ : Summable (fun k => b * term r k) := (summable_harmonicUtility hu hr).mul_left b
  have hsum := Summable.tsum_le_tsum
    (f := fun k => a * term p k + b * term r k) (g := term (a • p + b • r))
    ?_ (hs₁.add hs₂) (summable_harmonicUtility hu (hset hp hr ha hb hab))
  · rw [Summable.tsum_add hs₁ hs₂, tsum_mul_left, tsum_mul_left] at hsum
    exact hsum
  · intro k
    have hcv := (clipRate_convex_amounts hu (t := 1 + (k : ℝ)) (by positivity)).2
      (Set.mem_univ p) (Set.mem_univ r) ha hb hab
    simp only [smul_eq_mul] at hcv
    change a * (1 / ((k : ℝ) + 1) - clipRate W u p (1 + (k : ℝ))) +
        b * (1 / ((k : ℝ) + 1) - clipRate W u r (1 + (k : ℝ))) ≤
      1 / ((k : ℝ) + 1) - clipRate W u (a • p + b • r) (1 + (k : ℝ))
    nlinarith only [hcv, congrArg (· * (1 / ((k : ℝ) + 1))) hab]

/-- Thinning over a shift `v` gives exactly the shifted residual curve. -/
theorem residual_thin_shift {c : ι} (hc : c ∉ W)
    (hu : ∀ d ∈ insert c W, 0 ≤ u d) {s : ℝ} (hs : 0 ≤ s) :
    let r := residual W u p (u c)
    let p' := fun d => if d = c then u c * r else min (p d) (u d * r)
    residual (insert c W) u p' s = residual W u p (s + u c) := by
  dsimp only
  let R := residual W u p (s + u c)
  let r := residual W u p (u c)
  let p' := fun d => if d = c then u c * r else min (p d) (u d * r)
  have hu₀ (d : ι) (hd : d ∈ W) : 0 ≤ u d := hu d (mem_insert_of_mem hd)
  have huc := hu c (mem_insert_self _ _)
  have ht : 0 < 1 + u c := by linarith
  have ht' : 1 + u c ≤ 1 + (s + u c) := by linarith
  have hrate : R ≤ r := (clipRate_strictAnti hu₀).antitoneOn ht (ht.trans_le ht') ht'
  change clipRate (insert c W) u p' (1 + s) = R
  apply clipRate_eq_of_load hu (by linarith : 0 < 1 + s)
  have hmin (d : ι) (hd : d ∈ W) : min (p' d) (u d * R) = min (p d) (u d * R) := by
    simp only [p', ne_of_mem_of_not_mem hd hc, ite_false, min_assoc]
    rw [min_eq_right (mul_le_mul_of_nonneg_left hrate (hu₀ d hd))]
  have hcmin : min (p' c) (u c * R) = u c * R := by
    simp only [p', ite_true]
    exact min_eq_right (mul_le_mul_of_nonneg_left hrate huc)
  rw [clipLoad, sum_insert hc, hcmin, sum_congr rfl hmin]
  have heq := clipRate_spec (p := p) hu₀ (ht.trans_le ht')
  change (1 + (s + u c)) * R + ∑ d ∈ W, min (p d) (u d * R) = 1 at heq
  nlinarith only [heq]

theorem residual_antitone (hu : ∀ c ∈ W, 0 ≤ u c) :
    AntitoneOn (residual W u p) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 1 + a ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (add_pos_of_pos_of_nonneg zero_lt_one ha)
  have hb' : 1 + b ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (add_pos_of_pos_of_nonneg zero_lt_one hb)
  exact (clipRate_strictAnti hu).antitoneOn ha' hb' (add_le_add le_rfl hab)

theorem entropyGain_summable (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    {v : ℝ} (hv : 0 ≤ v) :
    Summable (fun k : ℕ => residual W u p k - residual W u p (k + v)) := by
  have hU : 0 ≤ ∑ c ∈ W, u c := sum_nonneg hu
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_harmonicExtension (add_nonneg hv hU))
  · intro k
    have hk : (k : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (Nat.cast_nonneg k)
    have hkv : (k : ℝ) + v ∈ Set.Ici 0 := Set.mem_Ici.mpr (by positivity)
    exact sub_nonneg.mpr ((residual_antitone hu) hk hkv (le_add_of_nonneg_right hv))
  · intro k
    have h₁ := clipRate_bounds hu hp (t := 1 + (k : ℝ)) (by positivity)
    have h₂ := clipRate_bounds hu hp (t := 1 + ((k : ℝ) + v)) (by positivity)
    have hleft : residual W u p k ≤ 1 / ((k : ℝ) + 1) := by
      simpa only [residual, add_comm 1 (k : ℝ)] using h₁.2
    have hright : 1 / ((k : ℝ) + 1 + (v + ∑ c ∈ W, u c)) ≤
        residual W u p (k + v) := by
      unfold residual
      rw [show (k : ℝ) + 1 + (v + ∑ c ∈ W, u c) =
        (1 + ((k : ℝ) + v)) + ∑ c ∈ W, u c by ring]
      exact h₂.1
    exact sub_le_sub hleft hright

private theorem residual_telescope (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c) :
    HasSum (fun k : ℕ => residual W u p k - residual W u p (k + 1)) (residual W u p 0) := by
  let r := fun k : ℕ => residual W u p k
  have hz : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero (g := fun k : ℕ => 1 / ((k : ℝ) + 1))
    · intro k
      exact (clipRate_pos hu (by positivity : 0 < 1 + (k : ℝ))).le
    · intro k
      simpa only [r, residual, add_comm 1 (k : ℝ)] using
        (clipRate_bounds hu hp (t := 1 + (k : ℝ)) (by positivity)).2
    · simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htel (N : ℕ) : (∑ k ∈ range N, (r k - r (k + 1))) = r 0 - r N := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  have hnonneg (k : ℕ) : 0 ≤ r k - r (k + 1) := by
    apply sub_nonneg.mpr
    have hk : (k : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (Nat.cast_nonneg k)
    have hk' : ((k + 1 : ℕ) : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (Nat.cast_nonneg (k + 1))
    exact (residual_antitone hu) hk hk' (by push_cast; linarith)
  have hsum : HasSum (fun k : ℕ => r k - r (k + 1)) (r 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr
    simp_rw [htel]
    simpa only [sub_zero] using tendsto_const_nhds.sub hz
  simpa only [r, Nat.cast_add, Nat.cast_one, Nat.cast_zero] using hsum

theorem entropyGain_basic (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    v * residual W u p 0 ≤ entropyGain W u p v := by
  have hsum := (residual_telescope hu hp).mul_left v
  unfold entropyGain
  rw [← hsum.tsum_eq]
  refine Summable.tsum_le_tsum ?_ hsum.summable (entropyGain_summable hu hp hv₀)
  intro k
  have hcv := (clipRate_convex (p := p) hu).2
    (Set.mem_Ioi.mpr (show 0 < 1 + (k : ℝ) by positivity))
    (Set.mem_Ioi.mpr (show 0 < 1 + ((k : ℝ) + 1) by positivity))
    (sub_nonneg.mpr hv₁) hv₀ (sub_add_cancel 1 v)
  rw [show (1 - v) • (1 + (k : ℝ)) + v • (1 + ((k : ℝ) + 1)) =
    1 + ((k : ℝ) + v) by simp only [smul_eq_mul]; ring] at hcv
  simp only [smul_eq_mul] at hcv
  unfold residual
  nlinarith only [hcv]

/-- The gain from thinning is the difference of the two genuinely summable objectives. -/
theorem harmonicUtility_thin_gain {c : ι} (hc : c ∉ W)
    (hu : ∀ d ∈ insert c W, 0 ≤ u d) (hp : ∀ d ∈ W, 0 ≤ p d) :
    let r := residual W u p (u c)
    let p' := fun d => if d = c then u c * r else min (p d) (u d * r)
    harmonicUtility (insert c W) u p' - harmonicUtility W u p = entropyGain W u p (u c) := by
  let r := residual W u p (u c)
  let p' := fun d => if d = c then u c * r else min (p d) (u d * r)
  have huW (d) (hd : d ∈ W) := hu d (mem_insert_of_mem hd)
  have huc := hu c (mem_insert_self _ _)
  have hr : 0 ≤ r := (clipRate_pos huW (t := 1 + u c) (by positivity)).le
  have hp' (d : ι) (hd : d ∈ insert c W) : 0 ≤ p' d := by
    by_cases heq : d = c
    · subst d
      simpa only [p', ite_true] using mul_nonneg huc hr
    · simp only [p', heq, ite_false]
      exact le_min (hp d ((mem_insert.mp hd).resolve_left heq)) (mul_nonneg (hu d hd) hr)
  change harmonicUtility (insert c W) u p' - harmonicUtility W u p = _
  unfold harmonicUtility entropyGain
  rw [← Summable.tsum_sub (summable_harmonicUtility hu hp') (summable_harmonicUtility huW hp)]
  congr 1
  funext k
  rw [show residual (insert c W) u p' k = _ from
    residual_thin_shift hc hu (Nat.cast_nonneg k)]
  ring

theorem entropyConstant_lt_decimal : entropyConstant < (0.776 : ℝ) := by
  rw [entropyConstant]
  have hden : 0 < Real.pi ^ 2 - 6 := by nlinarith [Real.pi_gt_three, Real.pi_pos]
  apply (div_lt_iff₀ hden).mpr
  nlinarith [Real.pi_gt_d4, sq_nonneg (Real.pi - 3.1415)]

private theorem affine_reciprocal_shape {A B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C) :
    AntitoneOn (fun x : ℝ => A + B / (x + C)) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => A + B / (x + C)) := by
  refine ⟨?_, convex_Ici 0, ?_⟩
  · intro x hx y hy hxy
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_left hB (add_pos_of_nonneg_of_pos hx hC) (add_le_add hxy le_rfl))
  · intro x hx y hy a b ha hb hab
    have hxp : x + C ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos hx hC)
    have hyp : y + C ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos hy hC)
    have hInv := (strictConvexOn_zpow (m := -1) (by decide) (by decide)).convexOn.2 hxp hyp ha hb hab
    simp only [zpow_neg_one, smul_eq_mul] at hInv
    rw [show a * (x + C) + b * (y + C) = a * x + b * y + C by linear_combination C * hab] at hInv
    have hm := mul_le_mul_of_nonneg_left hInv hB
    simp only [smul_eq_mul, div_eq_mul_inv]
    nlinarith only [hm, congrArg (A * ·) hab]

/-- Weighting the residual by the total potential utility preserves its decreasing convex shape. -/
theorem scaledResidual_shape (hu : ∀ c ∈ W, 0 ≤ u c) :
    let D := 1 + ∑ c ∈ W, u c
    AntitoneOn (fun t => (D + t) * residual W u p t) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (fun t => (D + t) * residual W u p t) := by
  let U := ∑ c ∈ W, u c
  let D := 1 + U
  let g := fun t : ℝ => (D + t) * residual W u p t
  let UJ := fun J : Finset ι => ∑ c ∈ J, u c
  let A := fun J : Finset ι => 1 - ∑ c ∈ W \ J, p c
  let f := fun J t => A J + A J * (U - UJ J) / (t + (1 + UJ J))
  have hU : 0 ≤ U := sum_nonneg hu
  have hUJ (J : Finset ι) (hJ : J ∈ W.powerset) : 0 ≤ UJ J :=
    sum_nonneg (fun c hc => hu c (mem_powerset.mp hJ hc))
  have hJU (J : Finset ι) (hJ : J ∈ W.powerset) : UJ J ≤ U :=
    sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hJ) (fun c hc _ => hu c hc)
  have hfactor (J : Finset ι) (hJ : J ∈ W.powerset) {t : ℝ} (ht : 0 ≤ t) :
      (D + t) * (A J / ((1 + t) + UJ J)) = f J t := by
    have hden : 0 < (1 + t) + UJ J := by
      have hnonneg := hUJ J hJ
      positivity
    unfold f
    rw [show t + (1 + UJ J) = (1 + t) + UJ J by ring]
    dsimp only [D]
    field_simp [hden.ne']
    <;> ring
  have hminor (J : Finset ι) (hJ : J ∈ W.powerset) {t : ℝ} (ht : 0 ≤ t) :
      f J t ≤ g t := by
    rw [← hfactor J hJ ht]
    exact mul_le_mul_of_nonneg_left
      (le_sup' (fun J => A J / ((1 + t) + UJ J)) hJ) (by dsimp [D]; positivity)
  have hactive {t : ℝ} (ht : 0 ≤ t) : ∃ J ∈ W.powerset, 0 ≤ A J ∧ g t = f J t := by
    obtain ⟨J, hJ, heq⟩ := exists_mem_eq_sup'
      (s := W.powerset) ⟨∅, mem_powerset.mpr (empty_subset W)⟩
      (fun J => A J / ((1 + t) + UJ J))
    have heq' : residual W u p t = A J / ((1 + t) + UJ J) := heq
    have hpos := clipRate_pos (p := p) hu (t := 1 + t) (by positivity)
    change 0 < residual W u p t at hpos
    rw [heq'] at hpos
    have hden : 0 < (1 + t) + UJ J := by
      have hnonneg := hUJ J hJ
      positivity
    refine ⟨J, hJ, ((div_pos_iff_of_pos_right hden).mp hpos).le, ?_⟩
    dsimp only [g]
    rw [heq', hfactor J hJ ht]
  have hshape (J : Finset ι) (hJ : J ∈ W.powerset) (hA : 0 ≤ A J) :
      AntitoneOn (f J) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (f J) :=
    affine_reciprocal_shape (mul_nonneg hA (sub_nonneg.mpr (hJU J hJ)))
      (add_pos_of_pos_of_nonneg zero_lt_one (hUJ J hJ))
  change AntitoneOn g (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) g
  refine ⟨?_, convex_Ici 0, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨J, hJ, hA, hj⟩ := hactive hy
    rw [hj]
    exact ((hshape J hJ hA).1 hx hy hxy).trans (hminor J hJ hx)
  · intro x hx y hy a b ha hb hab
    have hz : a • x + b • y ∈ Set.Ici (0 : ℝ) := (convex_Ici (0 : ℝ)) hx hy ha hb hab
    obtain ⟨J, hJ, hA, hj⟩ := hactive hz
    rw [hj]
    exact ((hshape J hJ hA).2.2 hx hy ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hminor J hJ hx) ha)
        (mul_le_mul_of_nonneg_left (hminor J hJ hy) hb))

private theorem weighted_difference_le {β r b : ℕ → ℝ} (hβ : Antitone β)
    (hβ₀ : ∀ k, 0 ≤ β k) (hrb : ∀ k, r k ≤ b k) (hzero : r 0 = b 0) (N : ℕ) :
    (∑ k ∈ range N, β k * (b k - b (k + 1))) ≤
      ∑ k ∈ range N, β k * (r k - r (k + 1)) := by
  let q := fun k => b k - r k
  have hq₀ : q 0 = 0 := sub_eq_zero.mpr hzero.symm
  have hq (k : ℕ) : 0 ≤ q k := sub_nonneg.mpr (hrb k)
  have hsum (n : ℕ) :
      (∑ k ∈ range n, β k * (q k - q (k + 1))) + β n * q n ≤ 0 := by
    induction n with
    | zero => simp [hq₀]
    | succ n ih =>
      rw [sum_range_succ]
      have hnext := mul_le_mul_of_nonneg_right (hβ (Nat.le_succ n)) (hq (n + 1))
      nlinarith only [ih, hnext]
  have hle : (∑ k ∈ range N, β k * (q k - q (k + 1))) ≤ 0 :=
    (le_add_of_nonneg_right (mul_nonneg (hβ₀ N) (hq N))).trans (hsum N)
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  convert hle using 1
  apply sum_congr rfl
  intro k _
  unfold q
  ring

theorem entropyGain_sharp_bound (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    (hU : 1 ≤ ∑ c ∈ W, u c) {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≤ 1) :
    residual W u p 0 * v / (entropyConstant * (∑ c ∈ W, u c) + v) ≤
      entropyGain W u p v := by
  let U := ∑ c ∈ W, u c
  let D := 1 + U
  let ρ := residual W u p
  let b := fun k : ℕ => ρ 0 * D / (D + k)
  let β := fun k : ℕ => v * (D + k + 1) / (D + k + v)
  let L := ρ 0 * D * v / (U * (D + v))
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD₂ : 2 ≤ D := by dsimp [D]; linarith
  have hρzero : 0 ≤ ρ 0 := (clipRate_pos (p := p) hu (t := 1 + 0) (by norm_num)).le
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hβ_nonneg (k : ℕ) : 0 ≤ β k := by dsimp [β]; positivity
  have hshape := scaledResidual_shape (p := p) hu
  change AntitoneOn (fun t => (D + t) * ρ t) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (fun t => (D + t) * ρ t) at hshape
  have hβ_anti : Antitone β := by
    intro a b hab
    have hβform (k : ℕ) : β k = v + (v * (1 - v)) / (D + k + v) := by
      have hden : 0 < D + (k : ℝ) + v := by positivity
      dsimp only [β]
      field_simp [hden.ne']
      <;> ring
    rw [hβform a, hβform b]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left
      (mul_nonneg hv₀.le (sub_nonneg.mpr hv₁)) (by positivity)
      (by exact add_le_add (add_le_add le_rfl (by exact_mod_cast hab)) le_rfl))
  have hrb (k : ℕ) : ρ k ≤ b k := by
    have hp : 0 < D + (k : ℝ) := by positivity
    have h := hshape.1 (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (Nat.cast_nonneg (α := ℝ) k)) (Nat.cast_nonneg (α := ℝ) k)
    simpa only [b, le_div_iff₀ hp, add_zero, mul_comm (ρ (k : ℝ)), mul_comm (ρ 0)] using h
  have hbzero : ρ 0 = b 0 := by simp [b, hDpos.ne']
  have hterm (k : ℕ) :
      β k * (ρ k - ρ (k + 1)) ≤ ρ k - ρ (k + v) := by
    have hk : (k : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (by positivity)
    have hk' : (k : ℝ) + 1 ∈ Set.Ici 0 := Set.mem_Ici.mpr (by positivity)
    have h := hshape.2.2 hk hk' (sub_nonneg.mpr hv₁) hv₀.le (sub_add_cancel 1 v)
    simp only [smul_eq_mul] at h
    rw [show (1 - v) * (k : ℝ) + v * ((k : ℝ) + 1) = (k : ℝ) + v by ring] at h
    let d := D + (k : ℝ)
    have hd : 0 < d + v := by dsimp [d]; positivity
    change v * (d + 1) / (d + v) * (ρ k - ρ (k + 1)) ≤ _
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    simp only [← add_assoc] at h
    change (d + v) * ρ (k + v) ≤
      (1 - v) * (d * ρ k) + v * ((d + 1) * ρ (k + 1)) at h
    nlinarith only [h]
  have hcomp (k : ℕ) :
      (2 * L) * (1 / ((k : ℝ) + 2) ^ 2) ≤ β k * (b k - b (k + 1)) := by
    let d := D + (k : ℝ)
    let p := (k : ℝ) + 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hp : 0 < p := by dsimp [p]; positivity
    have hdv : 0 < d + v := add_pos hd hv₀
    have hD_v : 0 < D + v := add_pos hDpos hv₀
    have hstep₁ : (1 / 2 : ℝ) ≤ U / D := by
      apply (le_div_iff₀ hDpos).mpr
      dsimp [D]
      linarith
    have hstep₂ : 2 / p ≤ D / d := by
      apply (div_le_div_iff₀ hp hd).mpr
      dsimp only [d, p]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hD₂) (Nat.cast_nonneg (α := ℝ) k)]
    have hsq : (2 / p) ^ 2 ≤ (D / d) ^ 2 := by
      simpa only [pow_two] using mul_le_mul hstep₂ hstep₂ (by positivity : 0 ≤ 2 / p)
        (by positivity : 0 ≤ D / d)
    have hmult := mul_le_mul hstep₁ hsq (by positivity : 0 ≤ (2 / p) ^ 2)
      (by positivity : 0 ≤ U / D)
    have hscaled := mul_le_mul_of_nonneg_left hmult hL
    calc
      (2 * L) * (1 / p ^ 2) = L * ((1 / 2) * (2 / p) ^ 2) := by
        field_simp [hp.ne']
        <;> ring
      _ ≤ L * (U / D * (D / d) ^ 2) := hscaled
      _ = ρ 0 * D * v / (d * (d * (D + v) / D)) := by
        dsimp only [L]
        field_simp [hp.ne', hd.ne', hDpos.ne', hUpos.ne', hD_v.ne']
        <;> ring
      _ ≤ ρ 0 * D * v / (d * (d + v)) := by
        apply div_le_div_of_nonneg_left (by positivity) (mul_pos hd hdv)
        apply mul_le_mul_of_nonneg_left _ hd.le
        apply (le_div_iff₀ hDpos).mpr
        dsimp only [d]
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hv₀.le]
      _ = β k * (b k - b (k + 1)) := by
        have hd1 : 0 < d + 1 := by positivity
        change ρ 0 * D * v / (d * (d + v)) =
          v * (d + 1) / (d + v) * (ρ 0 * D / d - ρ 0 * D / (D + ((k + 1 : ℕ) : ℝ)))
        rw [Nat.cast_add, Nat.cast_one]
        change _ = v * (d + 1) / (d + v) * (ρ 0 * D / d - ρ 0 * D / (D + ((k : ℝ) + 1)))
        rw [← add_assoc]
        change _ = v * (d + 1) / (d + v) * (ρ 0 * D / d - ρ 0 * D / (d + 1))
        field_simp [hd.ne', hdv.ne', hd1.ne']
        <;> ring
  have hfinite (N : ℕ) :
      (∑ k ∈ range N, (2 * L) * (1 / ((k : ℝ) + 2) ^ 2)) ≤
        ∑ k ∈ range N, (ρ k - ρ (k + v)) := by
    exact (sum_le_sum (fun k _ => hcomp k)).trans
      ((weighted_difference_le hβ_anti hβ_nonneg hrb (by simpa only [Nat.cast_zero] using hbzero) N).trans
        (sum_le_sum (fun k _ => by
          simpa only [Nat.cast_add, Nat.cast_one] using hterm k)))
  have hbaseline := hasSum_shifted_reciprocal_sq.mul_left (2 * L)
  have hactual := (entropyGain_summable hu hp hv₀.le).hasSum
  have hblN (k : ℕ) : 0 ≤ (2 * L) * (1 / ((k : ℝ) + 2) ^ 2) := by positivity
  have haN (k : ℕ) : 0 ≤ ρ k - ρ (k + v) :=
    sub_nonneg.mpr ((residual_antitone hu) (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (le_add_of_nonneg_right hv₀.le))
  have hGain : (2 * L) * (Real.pi ^ 2 / 6 - 1) ≤ entropyGain W u p v :=
    le_of_tendsto_of_tendsto' ((hasSum_iff_tendsto_nat_of_nonneg hblN _).mp hbaseline)
      ((hasSum_iff_tendsto_nat_of_nonneg haN _).mp hactual) hfinite
  have hec : 0 < entropyConstant := entropyConstant_pos
  have hidentity : (2 * L) * (Real.pi ^ 2 / 6 - 1) =
      ρ 0 * v * D / (entropyConstant * U * (D + v)) := by
    have hP : 0 < Real.pi ^ 2 - 6 := by nlinarith [Real.pi_gt_three, Real.pi_pos]
    have hDV : 0 < D + v := by positivity
    dsimp only [L, entropyConstant]
    field_simp [hP.ne', hDV.ne', hUpos.ne']
    <;> ring
  rw [hidentity] at hGain
  refine le_trans ?_ hGain
  change ρ 0 * v / (entropyConstant * U + v) ≤
    ρ 0 * v * D / (entropyConstant * U * (D + v))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hUpper : entropyConstant * U ≤ D := by
    have hlt := entropyConstant_lt_decimal.trans (by norm_num : (0.776 : ℝ) < 1)
    have h := mul_le_mul_of_nonneg_right hlt.le hUpos.le
    dsimp [D]
    linarith
  have hBalance : entropyConstant * U * (D + v) ≤ D * (entropyConstant * U + v) := by
    nlinarith only [mul_le_mul_of_nonneg_right hUpper hv₀.le]
  nlinarith only [mul_le_mul_of_nonneg_left hBalance (mul_nonneg hρzero hv₀.le)]

end AdditamentPB
