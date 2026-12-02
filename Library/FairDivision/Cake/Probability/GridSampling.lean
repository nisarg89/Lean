import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.UniformOn

/-!
# Sampling physical grid cuts at a fixed history

A legal prefix-cut reply must have the requested cumulative mass. For any
fixed physical threshold, ranks strictly below its cumulative mass must cut at
or below the threshold, and ranks strictly above cannot. The two rank intervals
have the same volume. No choice rule for a flat portion of the CDF is needed.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.GridSampling

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval

/-- The physical point returned by a measurable legal cut at a fresh uniform
rank has the agent's normalized law. The cut function already fixes the history
and agent. No existence or uniqueness of replies is assumed beyond legality
of the given function. -/
theorem uniform_cut_law (μ : Measure I) [IsProbabilityMeasure μ]
    (cut : I → I) (hcut_measurable : Measurable cut)
    (hcut : ∀ r, μ.real (Icc 0 (cut r)) = (r : ℝ)) :
    (volume : Measure I).map cut = μ := by
  apply Measure.ext_of_Iic
  intro x
  let c : I := ⟨μ.real (Iic x), measureReal_nonneg, measureReal_le_one⟩
  have hprefix (r : I) : μ.real (Iic (cut r)) = (r : ℝ) := by
    have heq : Iic (cut r) = Icc 0 (cut r) := by ext y; simp
    rw [heq, hcut r]
  have hlo : Iio c ⊆ cut ⁻¹' Iic x := by
    intro r hr
    change (r : ℝ) < μ.real (Iic x) at hr
    change cut r ≤ x
    apply le_of_not_gt
    intro h
    have hm := measureReal_mono (μ := μ) (Iic_subset_Iic.mpr h.le)
    rw [hprefix r] at hm
    exact hr.not_ge hm
  have hhi : cut ⁻¹' Iic x ⊆ Iic c := by
    intro r hr
    change cut r ≤ x at hr
    change (r : ℝ) ≤ μ.real (Iic x)
    rw [← hprefix r]
    exact measureReal_mono (Iic_subset_Iic.mpr hr)
  have hc : ENNReal.ofReal (c : ℝ) = μ (Iic x) := ofReal_measureReal
  rw [Measure.map_apply hcut_measurable measurableSet_Iic]
  exact le_antisymm
    (by simpa only [unitInterval.volume_Iic, hc] using measure_mono (μ := volume) hhi)
    (by simpa only [unitInterval.volume_Iio, hc] using measure_mono (μ := volume) hlo)

/-- Drawing an agent uniformly and independently of the uniform rank gives
exactly the average valuation at this fixed history. -/
theorem uniform_agent_cut_law {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : A → Measure I) [∀ a, IsProbabilityMeasure (μ a)]
    (cut : A → I → I) (hm : ∀ a, Measurable (cut a))
    (hcut : ∀ a r, (μ a).real (Icc 0 (cut a r)) = (r : ℝ)) :
    ((uniformOn (univ : Set A)).prod (volume : Measure I)).map
        (fun z : A × I => cut z.1 z.2) =
      (Fintype.card A : ℝ≥0∞)⁻¹ • (∑ a, μ a) := by
  let f : A × I → I := fun z => cut z.1 z.2
  have hf : Measurable f := by
    intro s hs
    have heq : f ⁻¹' s = ⋃ a : A, ({a} : Set A) ×ˢ (cut a ⁻¹' s) := by
      ext z
      simp [f]
    rw [heq]
    exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod ((hm a) hs)
  have hu : uniformOn (univ : Set A) =
      (Fintype.card A : ℝ≥0∞)⁻¹ • (Measure.count : Measure A) := by
    ext s hs
    rw [uniformOn_univ, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  ext s hs
  change (((uniformOn (univ : Set A)).prod (volume : Measure I)).map f) s = _
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), hu, lintegral_smul_measure,
    lintegral_count, tsum_fintype, Measure.smul_apply, Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change (volume : Measure I) (cut a ⁻¹' s) = μ a s
  rw [← Measure.map_apply (hm a) hs, uniform_cut_law (μ a) (cut a) (hm a) (hcut a)]

end FairDivision.Cake.GridSampling
