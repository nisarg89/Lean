import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The four-corner estimate on the unit circle
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.CircleFourCorners

open MeasureTheory Set
open scoped ENNReal

abbrev Circle := AddCircle (1 : ℝ)

private abbrev haar : Measure Circle := volume

private theorem shear_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → Circle) (hf : Measurable f) :
    MeasurePreserving (fun z : X × Circle => (z.1, f z.1 + z.2))
      (μ.prod haar) (μ.prod haar) := by
  let S := fun z : X × Circle => (z.1, f z.1 + z.2)
  have hm : Measurable S := measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  refine ⟨hm, ?_⟩
  ext E hE
  rw [Measure.map_apply hm hE, Measure.prod_apply (hm hE), Measure.prod_apply hE]
  apply lintegral_congr fun x => ?_
  exact measure_preimage_add haar (f x) (Prod.mk x ⁻¹' E)

/-- Keep the first point, add the first offset, and form the common sum of opposite corners. -/
def triangleMap (z : Circle × Circle × Circle) : Circle × Circle × Circle :=
  (z.1, z.1 + z.2.1, z.1 + (z.1 + z.2.1) + z.2.2)

/-- The two points and their common sum have the same independent uniform product law. -/
theorem triangleMap_measurePreserving :
    MeasurePreserving triangleMap (haar.prod (haar.prod haar)) (haar.prod (haar.prod haar)) := by
  let e := (MeasurableEquiv.prodAssoc : (Circle × Circle) × Circle ≃ᵐ Circle × Circle × Circle)
  have he : MeasurePreserving e ((haar.prod haar).prod haar) (haar.prod (haar.prod haar)) :=
    measurePreserving_prodAssoc haar haar haar
  have h₁ := (shear_preserving haar id measurable_id).prod (MeasurePreserving.id haar)
  have h₂ := shear_preserving (haar.prod haar) (fun z => z.1 + z.2)
    (measurable_fst.add measurable_snd)
  exact he.comp (h₂.comp (h₁.comp (he.symm e)))

private def pairEvent (H : Set Circle) : Set (Circle × Circle) :=
  {z | z.1 ∈ H ∧ z.2 - z.1 ∈ H}

private theorem measurableSet_pairEvent {H : Set Circle} (hH : MeasurableSet H) :
    MeasurableSet (pairEvent H) :=
  (measurable_fst hH).inter ((measurable_snd.sub measurable_fst) hH)

private def pairSection (H : Set Circle) (σ : Circle) : Set Circle :=
  (fun x => (x, σ)) ⁻¹' pairEvent H

private theorem pairSection_compl_measure (H : Set Circle) (hH : MeasurableSet H)
    (hhalf : haar H = (1 / 2 : ℝ≥0∞)) (σ : Circle) :
    haar (pairSection Hᶜ σ) = haar (pairSection H σ) := by
  let R := (fun x : Circle => σ - x) ⁻¹' H
  have hr : MeasurePreserving (fun x : Circle => σ - x) haar haar := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left haar σ).comp (Measure.measurePreserving_neg haar)
  have hR : MeasurableSet R := hr.measurable hH
  have hRh : haar R = (1 / 2 : ℝ≥0∞) :=
    (hr.measure_preimage hH.nullMeasurableSet).trans hhalf
  have hu := measure_union_add_inter (μ := haar) H hR
  rw [hhalf, hRh, ENNReal.add_halves] at hu
  have hc := measure_add_measure_compl (μ := haar) (hH.union hR)
  rw [UnitAddCircle.measure_univ] at hc
  change haar (Hᶜ ∩ Rᶜ) = haar (H ∩ R)
  rw [← compl_union]
  exact ((ENNReal.add_right_inj (measure_ne_top haar (H ∪ R))).mp (hu.trans hc.symm)).symm

private theorem lintegral_pairSection (H : Set Circle) (hH : MeasurableSet H) :
    (∫⁻ σ, haar (pairSection H σ) ∂haar) = haar H * haar H := by
  have hp : (haar.prod haar) (pairEvent H) = haar H * haar H := by
    have h := (shear_preserving haar id measurable_id).measure_preimage
      (measurableSet_pairEvent hH).nullMeasurableSet
    have hpre : (fun z : Circle × Circle => (z.1, id z.1 + z.2)) ⁻¹' pairEvent H =
        H ×ˢ H := by
      ext z
      change (z.1 ∈ H ∧ z.1 + z.2 - z.1 ∈ H) ↔ z.1 ∈ H ∧ z.2 ∈ H
      rw [add_comm z.1 z.2, add_sub_cancel_right]
    rw [hpre, Measure.prod_prod] at h
    exact h.symm
  exact (Measure.prod_apply_symm (measurableSet_pairEvent hH)).symm.trans hp

private theorem square_lintegral_le (f : Circle → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂haar) ^ 2 ≤ ∫⁻ x, f x * f x ∂haar := by
  let I := ∫⁻ x, f x * f x ∂haar
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq haar Real.HolderConjugate.two_two
    (f := f) (g := fun _ => 1) hf.aemeasurable measurable_const.aemeasurable
  have h' : (∫⁻ x, f x ∂haar) ≤ I ^ (1 / 2 : ℝ) := by
    simpa only [I, Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      UnitAddCircle.measure_univ, one_mul, ENNReal.rpow_two, pow_two] using h
  have hh := ENNReal.rpow_le_rpow h' (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_two] at hh
  exact hh

/-- The alternating four-corner event has probability at least one sixteenth. -/
theorem fourCorners (H : Set Circle) (hH : MeasurableSet H)
    (hhalf : volume H = (1 / 2 : ℝ≥0∞)) :
    (volume.prod (volume.prod volume) : Measure (Circle × Circle × Circle))
      {z | z.1 ∈ H ∧ z.1 + z.2.1 + z.2.2 ∈ H ∧
        z.1 + z.2.1 ∉ H ∧ z.1 + z.2.2 ∉ H} ≥ (1 / 16 : ℝ≥0∞) := by
  let G : Set (Circle × Circle × Circle) :=
    {z | z.2.1 ∈ pairSection H z.1 ∧ z.2.2 ∈ pairSection Hᶜ z.1}
  have hG : MeasurableSet G := by
    have hp : Measurable (fun z : Circle × Circle × Circle => (z.2.1, z.1)) :=
      (measurable_fst.comp measurable_snd).prodMk measurable_fst
    have hq : Measurable (fun z : Circle × Circle × Circle => (z.2.2, z.1)) :=
      (measurable_snd.comp measurable_snd).prodMk measurable_fst
    exact (hp (measurableSet_pairEvent hH)).inter (hq (measurableSet_pairEvent hH.compl))
  let e := (MeasurableEquiv.prodAssoc : (Circle × Circle) × Circle ≃ᵐ Circle × Circle × Circle)
  have he : MeasurePreserving e ((haar.prod haar).prod haar) (haar.prod (haar.prod haar)) :=
    measurePreserving_prodAssoc haar haar haar
  have hr : MeasurePreserving (fun z : Circle × Circle × Circle => (z.2.2, z.1, z.2.1))
      (haar.prod (haar.prod haar)) (haar.prod (haar.prod haar)) :=
    (Measure.measurePreserving_swap (μ := haar.prod haar) (ν := haar)).comp (he.symm e)
  have hmass := (hr.comp triangleMap_measurePreserving).measure_preimage hG.nullMeasurableSet
  have hpre : ((fun z : Circle × Circle × Circle => (z.2.2, z.1, z.2.1)) ∘ triangleMap) ⁻¹' G =
      {z | z.1 ∈ H ∧ z.1 + z.2.1 + z.2.2 ∈ H ∧
        z.1 + z.2.1 ∉ H ∧ z.1 + z.2.2 ∉ H} := by
    ext ⟨x, t, d⟩
    change (x ∈ H ∧ x + (x + t) + d - x ∈ H) ∧
      (x + t ∉ H ∧ x + (x + t) + d - (x + t) ∉ H) ↔
      x ∈ H ∧ x + t + d ∈ H ∧ x + t ∉ H ∧ x + d ∉ H
    rw [show x + (x + t) + d - x = x + t + d by abel,
      show x + (x + t) + d - (x + t) = x + d by abel, and_assoc]
  rw [hpre] at hmass
  change (1 / 16 : ℝ≥0∞) ≤ (haar.prod (haar.prod haar)) _
  rw [hmass, Measure.prod_apply hG]
  have hsection (σ : Circle) : Prod.mk σ ⁻¹' G = pairSection H σ ×ˢ pairSection Hᶜ σ := rfl
  simp_rw [hsection, Measure.prod_prod, pairSection_compl_measure H hH hhalf]
  have hρ : Measurable (fun σ => haar (pairSection H σ)) :=
    measurable_measure_prodMk_right (measurableSet_pairEvent hH)
  have hbound := square_lintegral_le _ hρ
  rw [lintegral_pairSection H hH, hhalf] at hbound
  convert hbound using 1
  norm_num [← pow_two, ← pow_mul, one_div, ← ENNReal.inv_pow]

end FairDivision.Cake.CircleFourCorners
