import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Median splitting and crossings on the unit circle
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.CircleUpperHalf

open MeasureTheory Set
open scoped ENNReal symmDiff

abbrev Circle := AddCircle (1 : ℝ)

private def translate (s : Circle) (H : Set Circle) : Set Circle :=
  (fun x => x + s) ⁻¹' H

private theorem volume_translate (s : Circle) (H : Set Circle) :
    volume (translate s H) = volume H :=
  measure_preimage_add_right volume s H

private theorem measurableSet_translate {H : Set Circle} (hH : MeasurableSet H) (s : Circle) :
    MeasurableSet (translate s H) := (measurable_id.add_const s) hH

/-- The two directions of crossing a measurable set have equal Haar mass. -/
theorem crossing_volume_eq (H : Set Circle) (hH : MeasurableSet H) (s : Circle) :
    volume {x | x ∈ H ∧ x + s ∉ H} = volume {x | x ∉ H ∧ x + s ∈ H} := by
  let K := translate s H
  have hK := measurableSet_translate hH s
  have h₁ := measure_sdiff_add_inter (μ := volume) H hK
  have h₂ := measure_sdiff_add_inter (μ := volume) K hH
  rw [inter_comm K H, show volume K = volume H from volume_translate s H] at h₂
  have heq := (ENNReal.add_left_inj (measure_ne_top volume (H ∩ K))).mp (h₁.trans h₂.symm)
  exact heq.trans (congrArg volume (by ext x; exact and_comm))

private def changes (H : Set Circle) (s : Circle) : Set Circle := H ∆ translate s H

private theorem changes_eq (H : Set Circle) (s : Circle) :
    changes H s = {x | (x ∈ H) ≠ (x + s ∈ H)} := by
  ext x
  by_cases hx : x ∈ H <;> by_cases hy : x + s ∈ H <;>
    simp [changes, translate, symmDiff_def, hx, hy]

private theorem translate_translate (s t : Circle) (H : Set Circle) :
    translate s (translate t H) = translate (s + t) H := by
  ext x
  simp [translate, add_assoc]

private theorem translate_changes (H : Set Circle) (s t : Circle) :
    translate s (changes H t) = translate s H ∆ translate (s + t) H := by
  rw [changes, translate, preimage_symmDiff]
  exact congrArg (fun U => translate s H ∆ U) (translate_translate s t H)

private theorem volume_changes_neg (H : Set Circle) (s : Circle) :
    volume (changes H (-s)) = volume (changes H s) := by
  rw [← volume_translate s (changes H (-s)), translate_changes, add_neg_cancel]
  change volume (translate s H ∆ _ ) = volume (H ∆ translate s H)
  rw [show translate 0 H = H by ext x; simp [translate], symmDiff_comm]

private theorem volume_changes_add (H : Set Circle) (s t : Circle) :
    volume (changes H (s + t)) ≤ volume (changes H s) + volume (changes H t) := by
  rw [← volume_translate s (changes H t), translate_changes]
  exact measure_symmDiff_le H (translate s H) (translate (s + t) H)

/-- A path of `m.natAbs` shifts has at most the sum of its one-step crossing masses. -/
theorem upperHalf_shift (ξ : Circle → ℝ) (_hξ : Measurable ξ) (H : Set Circle)
    (hH : MeasurableSet H) (horder : ∀ x ∈ H, ∀ y ∉ H, ξ y ≤ ξ x)
    (s : Circle) (m : ℤ) :
    volume {x | (x ∈ H) ≠ (x + m • s ∈ H)} ≤
      (2 * (m.natAbs : ℝ≥0∞)) * volume {x | ξ (x + s) ≤ ξ x} := by
  let A : Set Circle := {x | ξ (x + s) ≤ ξ x}
  let K := translate s H
  have hK := measurableSet_translate hH s
  have hforward : volume (H \ K) ≤ volume A :=
    measure_mono fun x hx => horder x hx.1 (x + s) hx.2
  have heq : volume (H \ K) = volume (K \ H) :=
    (crossing_volume_eq H hH s).trans (congrArg volume (by ext x; exact and_comm))
  have hone : volume (changes H s) ≤ 2 * volume A := by
    change volume (H ∆ K) ≤ _
    rw [measure_symmDiff_eq hH.nullMeasurableSet hK.nullMeasurableSet, ← heq, two_mul]
    exact add_le_add hforward hforward
  have hn (n : ℕ) : volume (changes H (n • s)) ≤ (n : ℝ≥0∞) * (2 * volume A) := by
    induction n with
    | zero => simp [changes, translate]
    | succ n ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact (volume_changes_add H (n • s) s).trans (add_le_add ih hone)
  rw [← changes_eq]
  change volume (changes H (m • s)) ≤ (2 * (m.natAbs : ℝ≥0∞)) * volume A
  rw [mul_comm (2 : ℝ≥0∞), mul_assoc]
  cases m with
  | ofNat n => simpa using hn n
  | negSucc n =>
    have hz : (Int.negSucc n : ℤ) • s = - (n.succ • s) := by
      rw [Int.negSucc_eq, neg_zsmul, add_zsmul, natCast_zsmul, one_zsmul, succ_nsmul]
    rw [hz, volume_changes_neg, Int.natAbs_negSucc]
    exact hn n.succ

private theorem exists_quantile (μ : Measure ℝ) [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (hp : 0 < p) (hpt : p < μ univ) :
    ∃ t : ℝ, μ (Iio t) ≤ p ∧ p ≤ μ (Iic t) := by
  have hi : (⨆ t : ℝ, μ (Iic t)) = μ univ := by
    rw [← monotone_Iic.measure_iUnion, iUnion_Iic]
  have hs : (⨅ t : ℝ, μ (Iic t)) = 0 := by
    rw [← monotone_Iic.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩]
    have he : (⋂ t : ℝ, Iic t) = ∅ :=
      iInter_Iic_eq_empty_iff.mpr (by simp)
    rw [he, measure_empty]
  let S := {t : ℝ | p ≤ μ (Iic t)}
  have hne : S.Nonempty := by
    by_contra hn
    have hb : (⨆ t : ℝ, μ (Iic t)) ≤ p := iSup_le fun t =>
      le_of_not_ge fun h => hn ⟨t, h⟩
    exact hpt.not_ge (hi ▸ hb)
  have hbdd : BddBelow S := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, μ (Iic t) < p := by
      by_contra! h
      exact hp.not_ge (hs ▸ le_iInf h)
    exact ⟨t, fun u hu => le_of_not_gt fun hut =>
      ht.not_ge (hu.trans (measure_mono (Iic_subset_Iic.mpr hut.le)))⟩
  let t := sInf S
  have hlo (u : ℝ) (hu : u < t) : μ (Iic u) ≤ p := by
    apply le_of_not_ge
    intro h
    exact hu.not_ge (csInf_le hbdd h)
  have hhi (u : ℝ) (hu : t < u) : p ≤ μ (Iic u) := by
    obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hne hu
    exact hv.trans (measure_mono (Iic_subset_Iic.mpr hvu.le))
  refine ⟨t, ?_, ?_⟩
  · have he : Iio t = ⋃ q : {q : ℚ // (q : ℝ) < t}, Iic (q.val : ℝ) := by
      ext x
      constructor
      · intro hx
        obtain ⟨q, hxq, hqt⟩ := exists_rat_btwn (show x < t from hx)
        exact mem_iUnion.mpr ⟨⟨q, hqt⟩, hxq.le⟩
      · intro hx
        obtain ⟨q, hq⟩ := mem_iUnion.mp hx
        exact lt_of_le_of_lt hq q.property
    rw [he, Monotone.measure_iUnion (fun i j hij => Iic_subset_Iic.mpr (by exact_mod_cast hij))]
    exact iSup_le fun q => hlo q.val q.property
  · have he : Iic t = ⋂ q : {q : ℚ // t < (q : ℝ)}, Iic (q.val : ℝ) := by
      ext x
      constructor
      · intro hx
        exact mem_iInter.mpr fun q => le_trans hx q.property.le
      · intro hx
        change x ≤ t
        apply le_of_not_gt
        intro htx
        obtain ⟨q, htq, hqx⟩ := exists_rat_btwn htx
        exact hqx.not_ge (mem_iInter.mp hx ⟨q, htq⟩)
    obtain ⟨q, htq, _⟩ := exists_rat_btwn (lt_add_one t)
    rw [he, Monotone.measure_iInter (fun i j hij => Iic_subset_Iic.mpr (by exact_mod_cast hij))
      (fun _ => measurableSet_Iic.nullMeasurableSet) ⟨⟨q, htq⟩, measure_ne_top μ _⟩]
    exact le_iInf fun u => hhi u.val u.property

/-- Each measurable subset of the circle can be cut to any smaller Haar mass. -/
private theorem exists_subset_volume (T : Set Circle) (hT : MeasurableSet T)
    {p : ℝ≥0∞} (hp : p ≤ volume T) :
    ∃ B ⊆ T, MeasurableSet B ∧ volume B = p := by
  by_cases hp0 : p = 0
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, by simp [hp0]⟩
  rcases lt_or_eq_of_le hp with hlt | heq
  · let e := AddCircle.measurableEquivIoc (1 : ℝ) 0
    let f : Circle → ℝ := fun x => (e x).val
    have hf : Measurable f := measurable_subtype_coe.comp e.measurable
    let μ := (volume.restrict T).map f
    have hμ : ∀ s : Set ℝ, MeasurableSet s → μ s = volume (f ⁻¹' s ∩ T) := by
      intro s hs
      change ((volume.restrict T).map f) s = _
      rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs)]
    have htotal : μ univ = volume T := by rw [hμ _ MeasurableSet.univ]; simp
    obtain ⟨t, hlo, hhi⟩ := exists_quantile μ (pos_iff_ne_zero.mpr hp0) (htotal ▸ hlt)
    have hnull : μ {t} = 0 := by
      let U := (Subtype.val : Ioc (0 : ℝ) (0 + 1) → ℝ) ⁻¹' {t}
      have hU : MeasurableSet U := measurable_subtype_coe (measurableSet_singleton t)
      have hpU := (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)).measure_preimage
        hU.nullMeasurableSet
      change volume (f ⁻¹' {t}) = (Measure.comap Subtype.val volume) U at hpU
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun _ hs => measurableSet_Ioc.subtype_image hs) _ hU] at hpU
      have hpre : volume (f ⁻¹' {t}) = 0 := by
        rw [hpU]
        exact measure_mono_null (by rintro x ⟨u, hu, rfl⟩; exact hu) (measure_singleton t)
      rw [hμ _ (measurableSet_singleton t)]
      exact measure_mono_null inter_subset_left hpre
    have he : μ (Iio t) = μ (Iic t) := measure_congr (Iio_ae_eq_Iic' hnull)
    exact ⟨f ⁻¹' Iic t ∩ T, inter_subset_right, (hf measurableSet_Iic).inter hT,
      (hμ _ measurableSet_Iic).symm.trans (le_antisymm (he ▸ hlo) hhi)⟩
  · exact ⟨T, Subset.rfl, hT, heq.symm⟩

/-- Choose the top half of the values, taking only as much of the median level as needed. -/
theorem upperHalf (ξ : Circle → ℝ) (hξ : Measurable ξ) :
    ∃ H : Set Circle, MeasurableSet H ∧ volume H = (1 / 2 : ℝ≥0∞) ∧
      ∀ x ∈ H, ∀ y ∉ H, ξ y ≤ ξ x := by
  let μ := (volume : Measure Circle).map ξ
  have hu : volume (univ : Set Circle) = 1 := UnitAddCircle.measure_univ
  have hμ (S : Set ℝ) (hS : MeasurableSet S) : μ S = volume (ξ ⁻¹' S) :=
    Measure.map_apply hξ hS
  have hμu : μ univ = 1 := by rw [hμ _ MeasurableSet.univ, preimage_univ, hu]
  obtain ⟨t, hlo, hhi⟩ := exists_quantile μ (p := 1 / 2) (by norm_num) (by rw [hμu]; norm_num)
  let A := ξ ⁻¹' Ioi t
  let T := ξ ⁻¹' {t}
  have hA : MeasurableSet A := hξ measurableSet_Ioi
  have hT : MeasurableSet T := hξ (measurableSet_singleton t)
  have hdis : Disjoint A T := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (show t < ξ x from hx).ne (show ξ x = t from hy).symm
  have hcompA : (ξ ⁻¹' Iic t)ᶜ = A := by ext x; simp [A, not_le]
  have hcompU : (ξ ⁻¹' Iio t)ᶜ = A ∪ T := by
    ext x
    simp only [A, T, mem_compl_iff, mem_preimage, mem_Iio, not_lt, mem_union, mem_Ioi,
      mem_singleton_iff]
    exact le_iff_lt_or_eq.trans (or_congr Iff.rfl eq_comm)
  have hAhalf : volume A ≤ 1 / 2 := by
    rw [hμ _ measurableSet_Iic] at hhi
    rw [← hcompA, measure_compl (hξ measurableSet_Iic) (measure_ne_top volume _), hu,
      ← ENNReal.sub_half ENNReal.one_ne_top]
    exact tsub_le_tsub_left hhi _
  have hhalfAT : (1 / 2 : ℝ≥0∞) ≤ volume A + volume T := by
    rw [hμ _ measurableSet_Iio] at hlo
    rw [← measure_union hdis hT, ← hcompU,
      measure_compl (hξ measurableSet_Iio) (measure_ne_top volume _), hu,
      ← ENNReal.sub_half ENNReal.one_ne_top]
    exact tsub_le_tsub_left hlo _
  have hrest : (1 / 2 : ℝ≥0∞) - volume A ≤ volume T :=
    tsub_le_iff_right.mpr (by simpa only [add_comm] using hhalfAT)
  obtain ⟨B, hBT, hB, hBmass⟩ := exists_subset_volume T hT hrest
  refine ⟨A ∪ B, hA.union hB, ?_, ?_⟩
  · rw [measure_union (hdis.mono_right hBT) hB, hBmass, add_tsub_cancel_of_le hAhalf]
  · intro x hx y hy
    have hyt : ξ y ≤ t := le_of_not_gt fun h => hy (Or.inl h)
    have htx : t ≤ ξ x := hx.elim (fun h : x ∈ A => (show t < ξ x from h).le)
      (fun h => (show ξ x = t from hBT h).symm.le)
    exact hyt.trans htx

end FairDivision.Cake.CircleUpperHalf
