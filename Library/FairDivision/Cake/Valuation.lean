import FairDivision.Cake.Geometry.MeasureIntervals
import Mathlib.Topology.Order.ProjIcc

/-! Normalized cake measures with their real-line interval presentation. -/

set_option autoImplicit false

namespace FairDivision.Cake

open MeasureTheory Set Filter

/-- An atomless finite cake measure whose total mass is one. -/
structure Valuation where
  toCakeMeasure : CakeMeasure
  normalized : toCakeMeasure.measure univ = 1

/-- The ambient real-line measure is supported on the unit cake. -/
noncomputable def Valuation.measure (valuation : Valuation) : Measure ℝ :=
  valuation.toCakeMeasure.measure.map (Subtype.val : Point → ℝ)

namespace Valuation

private theorem pointEmbedding : MeasurableEmbedding (Subtype.val : Point → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

/-- A probability measure of full mass on the cake defines a normalized cake measure. -/
noncomputable def ofRealMeasure (μ : Measure ℝ) (probability : IsProbabilityMeasure μ)
    (atomless : NullSingletonClass μ) (full : μ (Icc 0 1) = 1) : Valuation := by
  letI := probability
  letI := atomless
  refine ⟨⟨μ.comap (Subtype.val : Point → ℝ), inferInstance, ⟨?_⟩⟩, ?_⟩
  · intro x
    rw [pointEmbedding.comap_apply, Set.image_singleton, measure_singleton]
  · rw [pointEmbedding.comap_apply, Set.image_univ, Subtype.range_coe, full]

@[simp] theorem measure_ofRealMeasure (μ : Measure ℝ) (probability : IsProbabilityMeasure μ)
    (atomless : NullSingletonClass μ) (full : μ (Icc 0 1) = 1) :
    (ofRealMeasure μ probability atomless full).measure = μ := by
  let _ : IsProbabilityMeasure μ := probability
  change (μ.comap (Subtype.val : Point → ℝ)).map Subtype.val = μ
  rw [map_comap_subtype_coe measurableSet_Icc]
  exact Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 full)

instance probability (valuation : Valuation) : IsProbabilityMeasure valuation.measure where
  measure_univ := by
    rw [measure, pointEmbedding.map_apply, Set.preimage_univ, valuation.normalized]

instance atomless (valuation : Valuation) : NullSingletonClass valuation.measure where
  measure_singleton x := by
    rw [measure, pointEmbedding.map_apply]
    exact (Set.subsingleton_singleton.preimage pointEmbedding.injective).measure_zero _

theorem full (valuation : Valuation) : valuation.measure (Icc 0 1) = 1 := by
  have all : (Subtype.val : Point → ℝ) ⁻¹' Icc 0 1 = univ :=
    Set.eq_univ_of_forall (fun x : Point => x.property)
  rw [measure, pointEmbedding.map_apply, all, valuation.normalized]

private theorem ext_cake_measure (left right : Valuation)
    (equal : left.toCakeMeasure.measure = right.toCakeMeasure.measure) : left = right := by
  obtain ⟨⟨left, _, _⟩, _⟩ := left
  obtain ⟨⟨right, _, _⟩, _⟩ := right
  change left = right at equal
  subst right
  rfl

@[simp] theorem ofRealMeasure_measure (valuation : Valuation) :
    ofRealMeasure valuation.measure valuation.probability valuation.atomless valuation.full =
      valuation := by
  apply ext_cake_measure
  exact pointEmbedding.comap_map valuation.toCakeMeasure.measure

noncomputable def value (valuation : Valuation) (left right : ℝ) : ℝ :=
  valuation.measure.real (Icc left right)

/-- Evaluation on cake points agrees with the shared interval evaluation. -/
theorem value_coe_eq_eval (valuation : Valuation) (left right : Point) :
    valuation.value left right = valuation.toCakeMeasure.eval left right := by
  simp only [value, measure, CakeMeasure.eval, Measure.real, pointEmbedding.map_apply]
  rfl

end Valuation

/-- Physical length is a property of coordinates, independent of the valuation. -/
def length (left right : ℝ) : ℝ := right - left

/-- Project real endpoints onto the unit cake. -/
noncomputable abbrev clampPoint : ℝ → Point := projIcc 0 1 zero_le_one

namespace Valuation

/-- Clipping the endpoints preserves the ambient value. The boundary points have zero mass. -/
theorem value_eq_eval_clamp (valuation : Valuation) (left right : ℝ) :
    valuation.value left right = valuation.toCakeMeasure.eval (clampPoint left) (clampPoint right) := by
  rw [value, measure, CakeMeasure.eval, Measure.real, pointEmbedding.map_apply]
  apply congrArg ENNReal.toReal
  apply measure_congr
  let μ := valuation.toCakeMeasure.measure
  filter_upwards [μ.ae_ne (0 : Point), μ.ae_ne (1 : Point)] with x notZero notOne
  have lower : (0 : ℝ) < x.val := lt_of_le_of_ne x.property.1
    (fun h => notZero (Subtype.ext h.symm))
  have upper : x.val < (1 : ℝ) := lt_of_le_of_ne x.property.2
    (fun h => notOne (Subtype.ext h))
  apply propext
  change (left ≤ x.val ∧ x.val ≤ right) ↔
    (max 0 (min 1 left) ≤ x.val ∧ x.val ≤ max 0 (min 1 right))
  simp [min_le_iff, le_max_iff, x.property.1, x.property.2,
    not_le_of_gt lower, not_le_of_gt upper]

theorem continuous_value (valuation : Valuation) :
    Continuous (fun span : ℝ × ℝ => valuation.value span.1 span.2) := by
  have clampContinuous : Continuous clampPoint := continuous_projIcc
  refine ((Replay.continuous_eval valuation.toCakeMeasure).comp
    ((clampContinuous.comp continuous_fst).prodMk (clampContinuous.comp continuous_snd))).congr ?_
  intro span
  exact (valuation.value_eq_eval_clamp span.1 span.2).symm

theorem value_nonneg (valuation : Valuation) (left right : ℝ) :
    0 ≤ valuation.value left right := ENNReal.toReal_nonneg

@[simp] theorem value_self (valuation : Valuation) (point : ℝ) :
    valuation.value point point = 0 := by
  rw [value_eq_eval_clamp, CakeMeasure.eval_self]

@[simp] theorem value_cake (valuation : Valuation) : valuation.value 0 1 = 1 := by
  simp [value, Measure.real, valuation.full]

theorem value_mono (valuation : Valuation) {left right innerLeft innerRight : ℝ}
    (hle : left ≤ innerLeft) (hre : innerRight ≤ right) :
    valuation.value innerLeft innerRight ≤ valuation.value left right :=
  measureReal_mono (Icc_subset_Icc hle hre)

theorem value_add (valuation : Valuation) {left mid right : ℝ}
    (hlm : left ≤ mid) (hmr : mid ≤ right) :
    valuation.value left mid + valuation.value mid right = valuation.value left right := by
  simp only [value_eq_eval_clamp]
  have monotone : Monotone clampPoint := monotone_projIcc zero_le_one
  exact valuation.toCakeMeasure.eval_add (monotone hlm) (monotone hmr)

theorem continuousOn_cumulative (valuation : Valuation) (left right : ℝ) :
    ContinuousOn (valuation.value left) (Icc left right) :=
  (valuation.continuous_value.comp (continuous_const.prodMk continuous_id)).continuousOn

theorem continuousOn_reverse (valuation : Valuation) (left right : ℝ) :
    ContinuousOn (fun point => valuation.value point right) (Icc left right) :=
  (valuation.continuous_value.comp (continuous_id.prodMk continuous_const)).continuousOn

theorem cut_exists (valuation : Valuation) {left right amount : ℝ} (ordered : left ≤ right)
    (nonneg : 0 ≤ amount) (available : amount ≤ valuation.value left right) :
    ∃ point ∈ Icc left right, valuation.value left point = amount := by
  apply intermediate_value_Icc ordered (valuation.continuousOn_cumulative left right)
  exact ⟨by simpa using nonneg, available⟩

theorem reverse_cut_exists (valuation : Valuation) {left right amount : ℝ}
    (ordered : left ≤ right) (nonneg : 0 ≤ amount)
    (available : amount ≤ valuation.value left right) :
    ∃ point ∈ Icc left right, valuation.value point right = amount := by
  apply intermediate_value_Icc' ordered (valuation.continuousOn_reverse left right)
  exact ⟨by simpa using nonneg, available⟩

/-- A cut is the specialization of the shared cut-answer relation to a single measure. -/
theorem cutAnswers_iff (valuation : Valuation) (left right : Point) (amount : ℝ) :
    CutQuery.Answers (n := 1) (0, left, amount) (fun _ => valuation.toCakeMeasure) right ↔
      left ≤ right ∧ valuation.value left right = amount := by
  rw [value_coe_eq_eval]
  rfl

end Valuation
end FairDivision.Cake
