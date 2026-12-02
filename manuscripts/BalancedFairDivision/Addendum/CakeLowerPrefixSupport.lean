import BalancedFairDivision.Addendum.CakeRigidMeasureLedger
import BalancedFairDivision.Addendum.CakeLowerReplyBridge
import BalancedFairDivision.Addendum.CakeLowerHClipping
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Support and absolute continuity of the actual rigid prefix ledger. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerPrefixSupport

open CakeQueryModel CakeRigidMeasureLedger MeasureTheory Set Filter
open FairDivision.Cake.CumulativeLimits hiding Point
open scoped Topology NNReal ENNReal

open private clamp clamp_below clamp_above clamp_coe stieltjes stieltjes_interval
  HBlock.cdf_properties HBlock.uniformCdf HBlock.uniformCdf_properties HBlock.uniformValuation
  HBlock.orientedSlice HBlock.slice meanCdf meanCdf_properties prefixBlock extra extra_nonneg
  FixedCopies.cdf_properties from BalancedFairDivision.Addendum.CakeRigidMeasureLedger

private theorem clamp_lipschitz : LipschitzWith 1 clamp :=
  ((LipschitzWith.id.const_min 1).const_max 0).subtype_mk _

private theorem valuation_measure_eq {f : Point → ℝ} (hc : Continuous f) (hm : Monotone f)
    (hn : Normalized f) : (valuation hc hm hn).measure = (stieltjes hc hm).measure := by
  have hbot : Tendsto (stieltjes hc hm) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (show f (clamp x) = 0 by rw [clamp_below hx, hn.1]).symm
  have htop : Tendsto (stieltjes hc hm) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (show f (clamp x) = 1 by rw [clamp_above hx, hn.2]).symm
  have huniv : (stieltjes hc hm).measure univ = 1 := by
    rw [StieltjesFunction.measure_univ _ hbot htop, sub_zero, ENNReal.ofReal_one]
  have hfull : (stieltjes hc hm).measure (Icc 0 1) = 1 := by
    rw [stieltjes_interval, show clamp 0 = leftEndpoint from clamp_coe leftEndpoint,
      show clamp 1 = rightEndpoint from clamp_coe rightEndpoint, hn.1, hn.2, sub_zero,
      ENNReal.ofReal_one]
  simp only [valuation, FairDivision.Cake.Valuation.measure_ofRealMeasure]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change (stieltjes hc hm).measure (Icc 0 1)ᶜ = 0
  rw [measure_compl measurableSet_Icc (by rw [hfull]; exact ENNReal.one_ne_top),
    hfull, huniv, tsub_self]

/-- A Lipschitz cumulative gives an absolutely continuous realization. The
    complementary Stieltjes cumulative certifies domination by scaled length. -/
theorem valuation_absolutelyContinuous {f : Point → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : Continuous f) (hm : Monotone f) (hn : Normalized f) :
    (valuation hc hm hn).measure ≪ (volume : Measure ℝ) := by
  let F := stieltjes hc hm
  have hF : LipschitzWith K (F : ℝ → ℝ) := by
    change LipschitzWith K (f ∘ clamp)
    simpa only [mul_one] using hf.comp clamp_lipschitz
  let G : StieltjesFunction ℝ :=
    { toFun := fun x => (K : ℝ) * x - F x
      mono' := by
        intro a b hab
        have h := hF.dist_le_mul b a
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at h
        linarith [le_abs_self (F b - F a)]
      right_continuous' := fun _ =>
        ((continuous_const.mul continuous_id).sub hF.continuous).continuousAt.continuousWithinAt }
  have hsum : F.measure + G.measure = (K : ℝ≥0∞) • (volume : Measure ℝ) := by
    apply Measure.ext_of_Ioc' _ _ (fun {_ _} _ => by
      rw [Measure.add_apply]
      exact ENNReal.add_ne_top.mpr ⟨measure_Ioc_lt_top.ne, measure_Ioc_lt_top.ne⟩)
    intro a b hab
    rw [Measure.add_apply, StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc,
      Measure.smul_apply, Real.volume_Ioc]
    change ENNReal.ofReal (F b - F a) + ENNReal.ofReal (G b - G a) =
      (K : ℝ≥0∞) * ENNReal.ofReal (b - a)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (F.mono hab.le)) (sub_nonneg.mpr (G.mono hab.le)),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    congr 1
    change F b - F a + ((K : ℝ) * b - F b - ((K : ℝ) * a - F a)) = (K : ℝ) * (b - a)
    ring
  rw [valuation_measure_eq hc hm hn]
  intro s hs
  have hz := congrArg (fun μ : Measure ℝ => μ s) hsum
  rw [Measure.add_apply, Measure.smul_apply, hs, smul_zero] at hz
  exact (add_eq_zero.mp hz).1

/-- The oriented block CDF is saturated at zero to the left of its block. -/
theorem cdf_eq_zero_of_le (block : HBlock) (copy : Fin 2) {f : Point → ℝ}
    (hn : Normalized f) (x : Point) (hx : (x : ℝ) ≤ block.left) : block.cdf copy f x = 0 := by
  have hw := sub_pos.mpr block.ordered
  by_cases h : copy = 0
  · simp only [HBlock.cdf, HBlock.coordinate, ite_eq_left h]
    rw [clamp_below (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le), hn.1]
  · simp only [HBlock.cdf, HBlock.coordinate, ite_eq_right h]
    rw [clamp_above ((one_le_div hw).2 (by linarith)), hn.2, sub_self]

/-- The oriented block CDF is saturated at one to the right of its block. -/
theorem cdf_eq_one_of_ge (block : HBlock) (copy : Fin 2) {f : Point → ℝ}
    (hn : Normalized f) (x : Point) (hx : block.right ≤ (x : ℝ)) : block.cdf copy f x = 1 := by
  have hw := sub_pos.mpr block.ordered
  by_cases h : copy = 0
  · simp only [HBlock.cdf, HBlock.coordinate, ite_eq_left h]
    rw [clamp_above ((one_le_div hw).2 (by linarith)), hn.2]
  · simp only [HBlock.cdf, HBlock.coordinate, ite_eq_right h]
    rw [clamp_below (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le), hn.1, sub_zero]

/-- Use the ledger's own extended CDF, not a second realization. -/
private theorem valuation_block_mass (block : HBlock) (copy : Fin 2) {f : Point → ℝ}
    (hc : Continuous f) (hm : Monotone f) (hn : Normalized f) :
    let h := HBlock.cdf_properties block copy hc hm hn
    (valuation h.1 h.2.1 h.2.2).measure (Icc block.left block.right) = 1 := by
  dsimp only
  let l : Point := ⟨block.left, block.inside_left, block.ordered.le.trans block.inside_right⟩
  let r : Point := ⟨block.right, block.inside_left.trans block.ordered.le, block.inside_right⟩
  rw [valuation_measure_eq, stieltjes_interval, show clamp block.left = l from clamp_coe l,
    show clamp block.right = r from clamp_coe r, cdf_eq_zero_of_le block copy hn l le_rfl,
    cdf_eq_one_of_ge block copy hn r le_rfl, sub_zero, ENNReal.ofReal_one]

private theorem coordinate_lipschitz (block : HBlock) (copy : Fin 2) :
    ∃ K : ℝ≥0, LipschitzWith K (block.coordinate copy) := by
  have hw := sub_pos.mpr block.ordered
  let K : ℝ≥0 := ⟨(block.right - block.left)⁻¹, inv_nonneg.mpr hw.le⟩
  have affine (c : ℝ) (reverse : Bool) : LipschitzWith K (fun x : ℝ =>
      (if reverse then c - x else x - c) / (block.right - block.left)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    cases reverse <;> simp only [Bool.false_eq_true, ite_false, ite_true, Real.dist_eq, ← sub_div]
    · rw [show x - c - (y - c) = x - y by ring, abs_div, abs_of_pos hw, div_eq_inv_mul]
      rfl
    · rw [show c - x - (c - y) = -(x - y) by ring, abs_div, abs_of_pos hw, abs_neg,
        div_eq_inv_mul]
      rfl
  refine ⟨K, ?_⟩
  by_cases h : copy = 0
  · have ha := clamp_lipschitz.comp (affine block.left false)
    simp only [one_mul] at ha
    rw [show block.coordinate copy = clamp ∘ fun x => (x - block.left) /
      (block.right - block.left) by funext x; simp [HBlock.coordinate, h]]
    exact ha
  · have ha := clamp_lipschitz.comp (affine block.right true)
    simp only [one_mul] at ha
    rw [show block.coordinate copy = clamp ∘ fun x => (block.right - x) /
      (block.right - block.left) by funext x; simp [HBlock.coordinate, h]]
    exact ha

private theorem cdf_lipschitz (block : HBlock) (copy : Fin 2) {f : Point → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : ∃ L : ℝ≥0, LipschitzWith L (block.cdf copy f) := by
  obtain ⟨L, hL⟩ := coordinate_lipschitz block copy
  have h := hf.comp (hL.comp (LipschitzWith.subtype_val (s := Icc (0 : ℝ) 1)))
  refine ⟨K * L, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hxy := h.dist_le_mul x y
  simp only [Function.comp_apply, mul_one] at hxy
  by_cases he : copy = 0
  · simpa only [HBlock.cdf, ite_eq_left he] using hxy
  · simpa only [HBlock.cdf, ite_eq_right he, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using hxy

private theorem valuation_Ioc {f : Point → ℝ} (hc : Continuous f) (hm : Monotone f)
    (hn : Normalized f) (a b : ℝ) :
    (valuation hc hm hn).measure (Ioc a b) = ENNReal.ofReal (f (clamp b) - f (clamp a)) := by
  rw [valuation_measure_eq, StieltjesFunction.measure_Ioc]
  rfl

private theorem valuation_weighted {ι : Type*} [Fintype ι] {f : Point → ℝ}
    (hc : Continuous f) (hm : Monotone f) (hn : Normalized f)
    (g : ι → Point → ℝ) (gc : ∀ i, Continuous (g i)) (gm : ∀ i, Monotone (g i))
    (gn : ∀ i, Normalized (g i)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ x, f x = ∑ i, w i * g i x) :
    (valuation hc hm hn).measure = ∑ i, ENNReal.ofReal (w i) • (valuation (gc i) (gm i) (gn i)).measure := by
  apply Measure.ext_of_Ioc
  intro a b hab
  have hclamp : clamp a ≤ clamp b := max_le_max_left _ (min_le_min_left _ hab.le)
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, valuation_Ioc, hf]
  rw [← Finset.sum_sub_distrib, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub, ENNReal.ofReal_mul (hw i)]
  · intro i _
    rw [← mul_sub]
    exact mul_nonneg (hw i) (sub_nonneg.mpr (gm i hclamp))

/-- The actual ledger block corresponding to local index H/F/B/E. -/
noncomputable def blockAt {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (block : Fin 4) : HBlock :=
  prefixBlock (width := extent / 8) (by positivity) (by linarith)
    ⟨if copy = 0 then block.val else 7 - block.val, by
      have bounded := block.isLt
      split <;> omega⟩

theorem blockAt_left {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (block : Fin 4) : (blockAt positive full copy block).left =
      ((↑(if copy = 0 then block.val else 7 - block.val) : ℝ) * (extent / 8)) := rfl

theorem blockAt_right {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (block : Fin 4) : (blockAt positive full copy block).right =
      ((↑(if copy = 0 then block.val else 7 - block.val) : ℝ) + 1) * (extent / 8) := rfl

theorem prefix_block_eq {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) : (FixedCopies.prefix positive full).block copy = blockAt positive full copy 0 := rfl

/-- The fixed uniform bands in the actual ledger B block, indexed in local order. -/
noncomputable def bandAt {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (k : Fin 3) : HBlock :=
  let b := blockAt positive full copy 2
  ![HBlock.orientedSlice b copy (lo := 4 / 100) (hi := 6 / 100) (by norm_num) (by norm_num) (by norm_num),
    HBlock.orientedSlice b copy (lo := 44 / 100) (hi := 46 / 100) (by norm_num) (by norm_num) (by norm_num),
    HBlock.orientedSlice b copy (lo := 94 / 100) (hi := 96 / 100) (by norm_num) (by norm_num) (by norm_num)] k

/-- Fixed-agent indices are F/E/B/B. -/
def auxiliaryBlock (agent : Fin 4) : Fin 4 := ![1, 3, 2, 2] agent

def region (block : HBlock) : Set ℝ := Icc block.left block.right

/-- The ledger's cumulative realization for a single oriented block. -/
noncomputable def blockValuation (block : HBlock) (copy : Fin 2) {f : Point → ℝ}
    (hc : Continuous f) (hm : Monotone f) (hn : Normalized f) : Valuation :=
  let h := HBlock.cdf_properties block copy hc hm hn
  valuation h.1 h.2.1 h.2.2

/-- The actual uniform component used in the ledger. -/
noncomputable def uniformBlockValuation (block : HBlock) : Valuation := HBlock.uniformValuation block

/-- The H-only rows, mixed row, and fixed agents use their precise model supports.
    In particular the mixed row's three B bands are not enlarged to the whole B block. -/
noncomputable def agentSupport {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (agent : RigidAgent) : Set ℝ :=
  match agent with
  | (copy, .inl row) =>
    region (blockAt positive full copy 0) ∪
      if row = 1 then ⋃ k, region (bandAt positive full copy k) else ∅
  | (copy, .inr row) => region (blockAt positive full copy (auxiliaryBlock row))

private theorem uniform_ac (block : HBlock) :
    (HBlock.uniformValuation block).measure ≪ (volume : Measure ℝ) := by
  obtain ⟨_, h⟩ := cdf_lipschitz block 0 (LipschitzWith.subtype_val (s := Icc (0 : ℝ) 1))
  exact valuation_absolutelyContinuous h _ _ _

private theorem uniform_mass (block : HBlock) :
    (HBlock.uniformValuation block).measure (region block) = 1 :=
  valuation_block_mass block 0 continuous_subtype_val (fun _ _ h => h) ⟨rfl, rfl⟩

private theorem uniform_real_Icc_inside (block : HBlock) {a b : ℝ}
    (ha : block.left ≤ a) (hab : a ≤ b) (hb : b ≤ block.right) :
    (uniformBlockValuation block).measure.real (Icc a b) = (b - a) / (block.right - block.left) := by
  have hw := sub_pos.mpr block.ordered
  have formula (x : ℝ) (hl : block.left ≤ x) (hr : x ≤ block.right) :
      HBlock.uniformCdf block (clamp x) = (x - block.left) / (block.right - block.left) := by
    let p : Point := ⟨x, block.inside_left.trans hl, hr.trans block.inside_right⟩
    rw [show clamp x = p from clamp_coe p]
    change (clamp ((x - block.left) / (block.right - block.left)) : ℝ) = _
    change max 0 (min 1 ((x - block.left) / (block.right - block.left))) = _
    rw [min_eq_right ((div_le_one hw).2 (by linarith)),
      max_eq_right (div_nonneg (sub_nonneg.mpr hl) hw.le)]
  let h := HBlock.uniformCdf_properties block
  change (valuation h.1 h.2.1 h.2.2).measure.real (Icc a b) = _
  rw [Measure.real, valuation_measure_eq, stieltjes_interval, formula a ha (hab.trans hb),
    formula b (ha.trans hab) hb, ← sub_div, sub_sub_sub_cancel_right,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hab) hw.le)]

/-- A physical interval takes its clipped length divided by the uniform block width. -/
theorem uniform_real_Icc (block : HBlock) (a b : ℝ) :
    (uniformBlockValuation block).measure.real (Icc a b) =
      max 0 (min b block.right - max a block.left) / (block.right - block.left) := by
  let μ := (uniformBlockValuation block).measure
  have hzero : μ (region block)ᶜ = 0 := by
    have h := uniform_mass block
    change μ (Icc block.left block.right) = 1 at h
    change μ (Icc block.left block.right)ᶜ = 0
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), h, measure_univ, tsub_self]
  have hint : μ (Icc a b ∩ region block) = μ (Icc a b) := measure_inter_conull hzero
  change (μ (Icc a b)).toReal = _
  rw [← hint, region, Icc_inter_Icc]
  by_cases h : max a block.left ≤ min b block.right
  · rw [max_eq_right (sub_nonneg.mpr h)]
    exact uniform_real_Icc_inside block (le_max_right _ _) h (min_le_right _ _)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h), measure_empty, ENNReal.toReal_zero,
      max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), zero_div]

private theorem moving_measure {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (f : LocalCdfs) (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
    (fn : ∀ row, Normalized (f row)) (copy : Fin 2) (row : Fin 4) :
    let fixed := FixedCopies.prefix positive full
    let block := blockAt positive full copy 0
    let h := HBlock.cdf_properties block copy (fc (copy, row)) (fm (copy, row)) (fn (copy, row))
    (fixed.profile f fc fm fn (copy, .inl row)).measure =
      ENNReal.ofReal (1 / (1 + extra row)) • (valuation h.1 h.2.1 h.2.2).measure +
      ∑ k : Fin 3, ENNReal.ofReal (extra row / (1 + extra row) / 3) •
        (HBlock.uniformValuation (bandAt positive full copy k)).measure := by
  dsimp only
  let fixed := FixedCopies.prefix positive full
  let block := blockAt positive full copy 0
  let h := HBlock.cdf_properties block copy (fc (copy, row)) (fm (copy, row)) (fn (copy, row))
  let p := FixedCopies.cdf_properties fixed f fc fm fn copy row
  let g : Fin 4 → Point → ℝ := Fin.cases (block.cdf copy (f (copy, row)))
    (fun k => HBlock.uniformCdf (bandAt positive full copy k))
  let w : Fin 4 → ℝ := Fin.cases (1 / (1 + extra row)) (fun _ => extra row / (1 + extra row) / 3)
  have hp : 0 < 1 + extra row := by linarith [extra_nonneg row]
  have gc (i : Fin 4) : Continuous (g i) := by
    refine Fin.cases h.1 (fun k => (HBlock.uniformCdf_properties (bandAt positive full copy k)).1) i
  have gm (i : Fin 4) : Monotone (g i) := by
    refine Fin.cases h.2.1 (fun k => (HBlock.uniformCdf_properties (bandAt positive full copy k)).2.1) i
  have gn (i : Fin 4) : Normalized (g i) := by
    refine Fin.cases h.2.2 (fun k => (HBlock.uniformCdf_properties (bandAt positive full copy k)).2.2) i
  have hw (i : Fin 4) : 0 ≤ w i := by
    refine Fin.cases (div_nonneg zero_le_one hp.le)
      (fun _ => div_nonneg (div_nonneg (extra_nonneg row) hp.le) (by norm_num)) i
  have hf (x : Point) : fixed.cdf f copy row x = ∑ i, w i * g i x := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    let H := block.cdf copy (f (copy, row)) x
    let U (k : Fin 3) := HBlock.uniformCdf (bandAt positive full copy k) x
    let d := 1 + extra row
    change (H + extra row * ((U 0 + U 1 + U 2) / 3)) / d =
      1 / d * H + (extra row / d / 3 * U 0 + extra row / d / 3 * U 1 + extra row / d / 3 * U 2)
    ring
  change (valuation p.1 p.2.1 p.2.2).measure = _
  rw [valuation_weighted p.1 p.2.1 p.2.2 g gc gm gn w hw hf, Fin.sum_univ_succ]
  rfl

section Prefix

variable {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
variable (f : LocalCdfs) (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
variable (fn : ∀ row, Normalized (f row))

set_option quotPrecheck false in
local notation "P" => FixedCopies.profile (FixedCopies.prefix positive full) f fc fm fn

private theorem full_of_subset_of_full (v : Valuation) {s t : Set ℝ} (hst : s ⊆ t)
    (h : v.measure s = 1) : v.measure t = 1 := by
  apply le_antisymm
  · rw [← measure_univ (μ := v.measure)]
    exact measure_mono (subset_univ _)
  · rw [← h]
    exact measure_mono hst

theorem auxiliary_full (copy : Fin 2) (agent : Fin 4) :
    (P (copy, .inr agent)).measure (Icc (blockAt positive full copy (auxiliaryBlock agent)).left
      (blockAt positive full copy (auxiliaryBlock agent)).right) = 1 :=
  uniform_mass _

theorem h_only_full (copy : Fin 2) (row : Fin 4) (hne : row ≠ 1) :
    (P (copy, .inl row)).measure (Icc (blockAt positive full copy 0).left
      (blockAt positive full copy 0).right) = 1 := by
  rw [moving_measure positive full f fc fm fn copy row]
  simp only [extra, ite_eq_right hne, add_zero, div_one, ENNReal.ofReal_one, zero_div,
    ENNReal.ofReal_zero, zero_smul, Finset.sum_const_zero, one_smul]
  exact valuation_block_mass (blockAt positive full copy 0) copy (fc _) (fm _) (fn _)

/-- Every ledger agent gives full mass to its designated support. -/
theorem measure_agentSupport (agent : RigidAgent) :
    (P agent).measure (agentSupport positive full agent) = 1 := by
  obtain ⟨copy, row | aux⟩ := agent
  · by_cases hrow : row = 1
    · subst row
      rw [moving_measure positive full f fc fm fn copy 1]
      have hH := valuation_block_mass (blockAt positive full copy 0) copy
        (fc (copy, 1)) (fm (copy, 1)) (fn (copy, 1))
      let p := HBlock.cdf_properties (blockAt positive full copy 0) copy
        (fc (copy, 1)) (fm (copy, 1)) (fn (copy, 1))
      have hHv : (valuation p.1 p.2.1 p.2.2).measure (agentSupport positive full (copy, .inl 1)) = 1 :=
        full_of_subset_of_full _ (by exact subset_union_left) hH
      have hB (k : Fin 3) : (HBlock.uniformValuation (bandAt positive full copy k)).measure
          (agentSupport positive full (copy, .inl 1)) = 1 :=
        full_of_subset_of_full _ (by
          exact (subset_iUnion (fun j => region (bandAt positive full copy j)) k).trans subset_union_right)
          (uniform_mass _)
      simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, hHv, hB,
        mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by unfold extra; positivity),
        ← ENNReal.ofReal_add (by unfold extra; positivity) (Finset.sum_nonneg fun _ _ => by unfold extra; positivity)]
      norm_num [extra]
    · simpa [agentSupport, hrow, region] using h_only_full positive full f fc fm fn copy row hrow
  · exact auxiliary_full positive full f fc fm fn copy aux

/-- Two-sided local slope bounds (with nonnegative lower slope) carry over to absolute
    continuity of every agent in the actual fixed/displaced profile. -/
theorem profile_ac {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hslope : ∀ row, SlopeBounds lower upper (f row)) (agent : RigidAgent) :
    (P agent).measure ≪ (volume : Measure ℝ) := by
  obtain ⟨copy, row | aux⟩ := agent
  · have hu : 0 ≤ upper := by
      have h := hslope (copy, row) (show leftEndpoint ≤ rightEndpoint by exact zero_le_one)
      change lower * (1 - 0) ≤ _ ∧ _ ≤ upper * (1 - 0) at h
      linarith [h.1, h.2]
    let K : ℝ≥0 := ⟨upper, hu⟩
    have hL : LipschitzWith K (f (copy, row)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have oneSide {a b : Point} (hab : a ≤ b) :
          dist (f (copy, row) b) (f (copy, row) a) ≤ (K : ℝ) * dist b a := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (fm (copy, row) hab))]
        change _ ≤ upper * |(b : ℝ) - a|
        rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab))]
        exact (hslope (copy, row) hab).2
      rcases le_total y x with h | h
      · exact oneSide h
      · rw [dist_comm x y, dist_comm (f _ x) (f _ y)]
        exact oneSide h
    obtain ⟨_, hcdf⟩ := cdf_lipschitz (blockAt positive full copy 0) copy hL
    have hac := valuation_absolutelyContinuous hcdf
      (HBlock.cdf_properties _ _ (fc (copy, row)) (fm (copy, row)) (fn (copy, row))).1
      (HBlock.cdf_properties _ _ (fc (copy, row)) (fm (copy, row)) (fn (copy, row))).2.1
      (HBlock.cdf_properties _ _ (fc (copy, row)) (fm (copy, row)) (fn (copy, row))).2.2
    rw [moving_measure positive full f fc fm fn copy row]
    intro s hs
    simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, hac hs,
      fun k : Fin 3 => uniform_ac (bandAt positive full copy k) hs, smul_zero,
      Finset.sum_const_zero, add_zero]
  · exact uniform_ac (blockAt positive full copy (auxiliaryBlock aux))

end Prefix

private theorem slice_subset (block : HBlock) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (horder : lo < hi) (hhi : hi ≤ 1) :
    region (HBlock.slice block hlo horder hhi) ⊆ region block := by
  have hw := sub_nonneg.mpr block.ordered.le
  apply Icc_subset_Icc
  · change block.left ≤ block.left + (block.right - block.left) * lo
    linarith [mul_nonneg hw hlo]
  · change block.left + (block.right - block.left) * hi ≤ block.right
    linarith [mul_le_mul_of_nonneg_left hhi hw]

private theorem orientedSlice_subset (block : HBlock) (copy : Fin 2) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (horder : lo < hi) (hhi : hi ≤ 1) :
    region (HBlock.orientedSlice block copy hlo horder hhi) ⊆ region block := by
  unfold HBlock.orientedSlice
  split <;> exact slice_subset _ _ _ _

theorem bandAt_subset {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (k : Fin 3) :
    region (bandAt positive full copy k) ⊆ region (blockAt positive full copy 2) := by
  fin_cases k <;> exact orientedSlice_subset _ _ _ _ _

/-- The actual fixed band CDF is constant across its copy's H block. -/
theorem prefix_band_flat {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (x y : Point)
    (hx : (x : ℝ) ∈ region (blockAt positive full copy 0))
    (hy : (y : ℝ) ∈ region (blockAt positive full copy 0)) :
    (FixedCopies.prefix positive full).band copy x = (FixedCopies.prefix positive full).band copy y := by
  have flat (k : Fin 3) : HBlock.uniformCdf (bandAt positive full copy k) x =
      HBlock.uniformCdf (bandAt positive full copy k) y := by
    let band := bandAt positive full copy k
    have sub := bandAt_subset positive full copy k
    have hl : (blockAt positive full copy 2).left ≤ band.left :=
      (sub (show band.left ∈ region band from ⟨le_rfl, band.ordered.le⟩)).1
    have hr : band.right ≤ (blockAt positive full copy 2).right :=
      (sub (show band.right ∈ region band from ⟨band.ordered.le, le_rfl⟩)).2
    have hn : Normalized (Subtype.val : Point → ℝ) := ⟨rfl, rfl⟩
    change band.cdf 0 Subtype.val x = band.cdf 0 Subtype.val y
    fin_cases copy
    · have hsep : (blockAt positive full 0 0).right ≤ (blockAt positive full 0 2).left := by
        norm_num [blockAt_right, blockAt_left]
        linarith
      exact (cdf_eq_zero_of_le band 0 hn x (hx.2.trans (hsep.trans hl))).trans
        (cdf_eq_zero_of_le band 0 hn y (hy.2.trans (hsep.trans hl))).symm
    · have hsep : (blockAt positive full 1 2).right ≤ (blockAt positive full 1 0).left := by
        norm_num [blockAt_right, blockAt_left]
        linarith
      exact (cdf_eq_one_of_ge band 0 hn x (hr.trans (hsep.trans hx.1))).trans
        (cdf_eq_one_of_ge band 0 hn y (hr.trans (hsep.trans hy.1))).symm
  let b := bandAt positive full copy
  change meanCdf (b 0) (b 1) (b 2) x = meanCdf (b 0) (b 1) (b 2) y
  unfold meanCdf
  exact congrArg (fun z : ℝ => z / 3) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (flat 0) (flat 1)) (flat 2))

private theorem h_disjoint_band {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (k : Fin 3) :
    Disjoint (region (blockAt positive full copy 0)) (region (bandAt positive full copy k)) := by
  apply Disjoint.mono_right (bandAt_subset positive full copy k)
  apply Set.disjoint_left.mpr
  intro x hh hb
  fin_cases copy <;> simp only [region, mem_Icc, blockAt_left, blockAt_right] at hh hb <;>
    norm_num at hh hb <;> linarith [hh.1, hh.2, hb.1, hb.2]

private theorem bands_disjoint {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (region (bandAt positive full copy i)) (region (bandAt positive full copy j)) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  fin_cases copy <;> fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    norm_num [region, bandAt, HBlock.orientedSlice, HBlock.slice, blockAt_left, blockAt_right] at hi hj
    linarith [hi.1, hi.2, hj.1, hj.2]

private theorem measure_zero_of_disjoint_full (v : Valuation) {block : HBlock} {s : Set ℝ}
    (hfull : v.measure (region block) = 1) (hd : Disjoint s (region block)) : v.measure s = 0 := by
  apply measure_mono_null (show s ⊆ (region block)ᶜ from Set.disjoint_left.mp hd)
  have hm : MeasurableSet (region block) := measurableSet_Icc
  rw [measure_compl hm (measure_ne_top _ _), hfull, measure_univ, tsub_self]

/-- The two halves of the prefix, in physical order. -/
def copySupport (extent : ℝ) (copy : Fin 2) : Set ℝ :=
  if copy = 0 then Icc 0 (extent / 2) else Icc (extent / 2) extent

theorem blockAt_subset_copy {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (block : Fin 4) : region (blockAt positive full copy block) ⊆ copySupport extent copy := by
  fin_cases copy <;> fin_cases block <;>
    apply Icc_subset_Icc <;> (first | rw [blockAt_left] | rw [blockAt_right]) <;> norm_num <;> linarith

theorem agentSupport_subset_copy {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (agent : RigidAgent) : agentSupport positive full agent ⊆ copySupport extent agent.1 := by
  obtain ⟨copy, row | aux⟩ := agent
  · apply union_subset (blockAt_subset_copy positive full copy 0)
    by_cases h : row = 1
    · rw [ite_eq_left h]
      exact iUnion_subset fun k => (bandAt_subset positive full copy k).trans
        (blockAt_subset_copy positive full copy 2)
    · rw [ite_eq_right h]
      exact empty_subset _
  · exact blockAt_subset_copy positive full copy (auxiliaryBlock aux)

theorem copySupport_subset_prefix {extent : ℝ} (positive : 0 < extent) (copy : Fin 2) :
    copySupport extent copy ⊆ Icc 0 extent := by
  unfold copySupport
  split <;> apply Icc_subset_Icc <;> linarith

section Prefix

variable {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
variable (f : LocalCdfs) (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
variable (fn : ∀ row, Normalized (f row))

set_option quotPrecheck false in
local notation "P" => FixedCopies.profile (FixedCopies.prefix positive full) f fc fm fn

theorem profile_copy_full (agent : RigidAgent) : (P agent).measure (copySupport extent agent.1) = 1 :=
  full_of_subset_of_full _ (agentSupport_subset_copy positive full agent)
    (measure_agentSupport positive full f fc fm fn agent)

theorem profile_prefix_full (agent : RigidAgent) : (P agent).measure (Icc 0 extent) = 1 :=
  full_of_subset_of_full _ (copySupport_subset_prefix positive agent.1)
    (profile_copy_full positive full f fc fm fn agent)

open CakeLowerReplyBridge

theorem profile16_ac {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hslope : ∀ row, SlopeBounds lower upper (f row)) (i : Fin 16) :
    ((profile16 P) i).measure ≪ (volume : Measure ℝ) :=
  profile_ac positive full f fc fm fn hlower hslope (agentEquiv.symm i)

theorem profile16_prefix_full (i : Fin 16) : ((profile16 P) i).measure (Icc 0 extent) = 1 :=
  profile_prefix_full positive full f fc fm fn (agentEquiv.symm i)

theorem profile16_support (agent : RigidAgent) :
    ((profile16 P) (agentEquiv agent)).measure (agentSupport positive full agent) = 1 := by
  rw [profile16_at]
  exact measure_agentSupport positive full f fc fm fn agent

theorem profile16_h_only_full (copy : Fin 2) (row : Fin 4) (hne : row ≠ 1) :
    ((profile16 P) (agentEquiv (copy, .inl row))).measure
      (region (blockAt positive full copy 0)) = 1 := by
  rw [profile16_at]
  exact h_only_full positive full f fc fm fn copy row hne

theorem profile16_auxiliary_full (copy : Fin 2) (agent : Fin 4) :
    ((profile16 P) (agentEquiv (copy, .inr agent))).measure
      (region (blockAt positive full copy (auxiliaryBlock agent))) = 1 := by
  rw [profile16_at]
  exact auxiliary_full positive full f fc fm fn copy agent

theorem auxiliary_interval_value (copy : Fin 2) (agent : Fin 4) (a b : ℝ) :
    let block := blockAt positive full copy (auxiliaryBlock agent)
    ((profile16 P) (agentEquiv (copy, .inr agent))).measure.real (Icc a b) =
      max 0 (min b block.right - max a block.left) / (block.right - block.left) := by
  dsimp only
  rw [profile16_at]
  exact uniform_real_Icc _ a b

/-- The mixed row's H component and three band components, with their exact
    post-normalization weights from the ledger. -/
theorem mixed_measure (copy : Fin 2) :
    let t : ℝ := 1 / 4 + 1 / 10000
    ((profile16 P) (agentEquiv (copy, .inl 1))).measure =
      ENNReal.ofReal (1 / (1 + 3 * t)) •
        (blockValuation (blockAt positive full copy 0) copy (fc (copy, 1)) (fm (copy, 1)) (fn (copy, 1))).measure +
      ∑ k : Fin 3, ENNReal.ofReal (t / (1 + 3 * t)) •
        (uniformBlockValuation (bandAt positive full copy k)).measure := by
  dsimp only
  rw [profile16_at, moving_measure positive full f fc fm fn copy 1]
  norm_num [extra, blockValuation, uniformBlockValuation]

/-- The mixed row assigns exactly one normalized band weight to each physical band. -/
theorem mixed_band_value_eq (copy : Fin 2) (k : Fin 3) :
    let t : ℝ := 1 / 4 + 1 / 10000
    ((profile16 P) (agentEquiv (copy, .inl 1))).measure.real
      (region (bandAt positive full copy k)) = t / (1 + 3 * t) := by
  dsimp only
  let t : ℝ := 1 / 4 + 1 / 10000
  let w := t / (1 + 3 * t)
  let s := region (bandAt positive full copy k)
  let h := blockValuation (blockAt positive full copy 0) copy (fc (copy, 1)) (fm (copy, 1)) (fn (copy, 1))
  have hH : h.measure s = 0 :=
    measure_zero_of_disjoint_full h (valuation_block_mass _ _ (fc _) (fm _) (fn _))
      (h_disjoint_band positive full copy k).symm
  have hB (j : Fin 3) (hne : j ≠ k) :
      (uniformBlockValuation (bandAt positive full copy j)).measure s = 0 :=
    measure_zero_of_disjoint_full _ (uniform_mass _) (bands_disjoint positive full copy hne).symm
  have hself : (uniformBlockValuation (bandAt positive full copy k)).measure s = 1 := uniform_mass _
  change ((profile16 P) (agentEquiv (copy, .inl 1))).measure.real s = w
  rw [Measure.real, mixed_measure positive full f fc fm fn copy, Measure.add_apply, Measure.finsetSum_apply]
  change ((ENNReal.ofReal (1 / (1 + 3 * t)) • h.measure) s +
    ∑ j : Fin 3, (ENNReal.ofReal w • (uniformBlockValuation (bandAt positive full copy j)).measure) s).toReal = w
  simp only [Measure.smul_apply, smul_eq_mul, hH, mul_zero, zero_add]
  rw [Finset.sum_eq_single k (fun j _ hne => by rw [hB j hne, mul_zero]) (by simp), hself, mul_one,
    ENNReal.toReal_ofReal (by dsimp [w, t]; positivity)]

theorem mixed_band_value_ge (copy : Fin 2) (k : Fin 3) :
    let t : ℝ := 1 / 4 + 1 / 10000
    t / (1 + 3 * t) ≤ ((profile16 P) (agentEquiv (copy, .inl 1))).measure.real
      (region (bandAt positive full copy k)) :=
  (mixed_band_value_eq positive full f fc fm fn copy k).ge

open CakeQueryLowerHeadline CakeLowerHClipping CakeLowerPrefixRetention
open BalancedFairDivision.Addendum.CakePrefixGeometry (Meets prefixExtras)

/-- Instantiate copy selection and H clipping for the displaced prefix profile. -/
theorem exists_prefix_H_chain {lower upper ε : ℝ} (hlower : 0 ≤ lower)
    (hslope : ∀ row, SlopeBounds lower upper (f row)) {d : Division 16}
    (slots : OrderedSlots d) (accepted : Acceptable ε (profile16 P) d)
    (hε : ε < 1 / 16) (hextent : extent = (1 / 16 - ε) / 2) :
    let H := fun c => blockAt positive full c 0
    let E := fun c => blockAt positive full c 3
    ∃ (retained : Fin 16 → Bool) (copy : Fin 2) (n : ℕ), 0 < n ∧
      (∀ i, 0 < prefixValue (profile16 P) slots extent (i, retained i)) ∧
      (∀ s ∈ prefixExtras slots.left slots.right extent retained,
        ¬ Meets (slots.left s) (slots.right s) (if copy = 0 then 0 else (E 1).right)
          (if copy = 0 then (E 0).left else extent)) ∧
      (∀ s ∈ prefixExtras slots.left slots.right extent retained,
        ¬ Meets (slots.left s) (slots.right s) (H copy).left (H copy).right) ∧
      Nonempty (ClipChain slots retained (H copy).left (H copy).right n) := by
  dsimp only
  let H := fun c => blockAt positive full c 0
  let E := fun c => blockAt positive full c 3
  have hHright (c : Fin 2) : (H c).right ≤ extent := by
    have sub := (blockAt_subset_copy positive full c 0).trans (copySupport_subset_prefix positive c)
    exact (sub (show (H c).right ∈ region (H c) from ⟨(H c).ordered.le, le_rfl⟩)).2
  have hLE : (H 0).right ≤ (E 0).left := by
    simp [H, E, blockAt_right, blockAt_left]
    linarith
  have hRE : (E 1).right ≤ (H 1).left := by
    norm_num [H, E, blockAt_right, blockAt_left]
    linarith
  have hEE : (E 0).right ≤ (E 1).left := by
    norm_num [E, blockAt_right, blockAt_left]
  have hne : agentEquiv (0, .inr 1) ≠ agentEquiv (1, .inr 1) := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (agentEquiv.injective h))
  exact exists_clean_H_chain slots accepted hε hextent
    (profile16_ac positive full f fc fm fn hlower hslope)
    (profile16_prefix_full positive full f fc fm fn)
    (fun c => (H c).left) (fun c => (H c).right) (fun c => (H c).inside_left)
    (fun c => (H c).ordered) hHright full hLE hRE hEE hne
    (profile16_auxiliary_full positive full f fc fm fn 0 1)
    (profile16_auxiliary_full positive full f fc fm fn 1 1)

/-- The four moving rows, as labels in the headline profile. -/
def rowEmbedding (copy : Fin 2) : Fin 4 ↪ Fin 16 :=
  ⟨fun row => agentEquiv (copy, .inl row), fun _ _ h => Sum.inl.inj (congrArg Prod.snd (agentEquiv.injective h))⟩

/-- The fixed F agent in a copy. -/
def fAgent (copy : Fin 2) : Fin 16 := agentEquiv (copy, .inr 0)

/-- Local F guards against its copy's fixed B/E agents; local E guards against the
    entire opposite copy. These are exactly the support premises of `ClipChain.roles`. -/
theorem prefix_blocked (copy : Fin 2) (owner : Fin 16)
    (hrow : owner ∉ Set.range (rowEmbedding copy)) (hf : owner ≠ fAgent copy) :
    Nonempty (Blocked (profile := profile16 P) owner (blockAt positive full copy 0).left
      (blockAt positive full copy 0).right) := by
  generalize hlabel : agentEquiv.symm owner = label
  have heq : owner = agentEquiv label := by rw [← hlabel, Equiv.apply_symm_apply]
  obtain ⟨other, agent⟩ := label
  subst owner
  by_cases hcopy : other = copy
  · subst other
    cases agent with
    | inl row => exact (hrow ⟨row, rfl⟩).elim
    | inr aux =>
      have hn : aux ≠ 0 := fun h => hf (by subst aux; rfl)
      let F := blockAt positive full copy 1
      let A := blockAt positive full copy (auxiliaryBlock aux)
      refine ⟨⟨fAgent copy, hf, F.left, F.right, A.left, A.right, ?_,
        profile16_auxiliary_full positive full f fc fm fn copy aux, ?_⟩⟩
      · exact profile16_auxiliary_full positive full f fc fm fn copy 0
      · fin_cases copy <;> fin_cases aux <;> try contradiction
        · left; constructor <;> norm_num [F, A, auxiliaryBlock, blockAt_left, blockAt_right]; linarith
        · left; constructor <;> norm_num [F, A, auxiliaryBlock, blockAt_left, blockAt_right]
        · left; constructor <;> norm_num [F, A, auxiliaryBlock, blockAt_left, blockAt_right]
        · right; constructor <;> norm_num [F, A, auxiliaryBlock, blockAt_left, blockAt_right]; linarith
        · right; constructor <;> norm_num [F, A, auxiliaryBlock, blockAt_left, blockAt_right]
        · right; constructor <;> norm_num [F, A, auxiliaryBlock, blockAt_left, blockAt_right]
  · let E := blockAt positive full copy 3
    have hn : agentEquiv (other, agent) ≠ agentEquiv (copy, .inr 1) :=
      fun h => hcopy (congrArg Prod.fst (agentEquiv.injective h))
    have hE := profile16_auxiliary_full positive full f fc fm fn copy 1
    have hother := profile_copy_full positive full f fc fm fn (other, agent)
    fin_cases copy <;> fin_cases other <;> try contradiction
    · refine ⟨⟨agentEquiv (0, .inr 1), hn, E.left, E.right, extent / 2, extent, hE,
        ?_, Or.inl ⟨?_, ?_⟩⟩⟩
      · rw [profile16_at]
        exact hother
      · norm_num [E, blockAt_left, blockAt_right]; linarith
      · norm_num [E, blockAt_right]; linarith
    · refine ⟨⟨agentEquiv (1, .inr 1), hn, E.left, E.right, 0, extent / 2, hE,
        ?_, Or.inr ⟨?_, ?_⟩⟩⟩
      · rw [profile16_at]
        exact hother
      · norm_num [E, blockAt_left]; linarith
      · norm_num [E, blockAt_left, blockAt_right]; linarith

/-- Instantiate the H-clip owner classification for the actual prefix profile. -/
theorem prefix_H_roles {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hslope : ∀ row, SlopeBounds lower upper (f row)) {d : Division 16}
    {slots : OrderedSlots d} {retained : Fin 16 → Bool} {n : ℕ} (copy : Fin 2)
    (chain : ClipChain slots retained (blockAt positive full copy 0).left
      (blockAt positive full copy 0).right n) (complete : IsComplete d)
    (hret : ∀ i, 0 < prefixValue (profile16 P) slots extent (i, retained i)) :
    (∀ r, r ≠ 1 → ∃ i, (chain.slot i).1 = rowEmbedding copy r) ∧
    (∀ i, (chain.slot i).1 ∈ Set.range (rowEmbedding copy) ∨ (chain.slot i).1 = fAgent copy) :=
  chain.roles complete (profile16_ac positive full f fc fm fn hlower hslope) hret
    (rowEmbedding copy) (fAgent copy) (profile16_h_only_full positive full f fc fm fn copy)
    (prefix_blocked positive full f fc fm fn copy)

end Prefix


end FairDivision.BF.Addendum.CakeLowerPrefixSupport
