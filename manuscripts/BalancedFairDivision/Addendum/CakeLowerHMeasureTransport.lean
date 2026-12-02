import BalancedFairDivision.Addendum.CakeLowerPrefixSupport
import BalancedFairDivision.Addendum.CakeLowerHClipping
import BalancedFairDivision.Addendum.CakeLowerLocalH
import BalancedFairDivision.Addendum.CakeLowerReplyBridge
import BalancedFairDivision.Addendum.CakeRigidMeasureLedger
import Mathlib.Topology.Order.IntermediateValue

/-! Transport the ledger's H CDF to the actual clipped division, in either copy orientation. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerHMeasureTransport

open Set MeasureTheory CakeQueryModel CakeQueryLowerHeadline CakeRigidMeasureLedger
open CakeLowerReplyBridge (agentEquiv profile16 profile16_at)
open CakeLowerPrefixRetention (OrderedSlots)
open CakeLowerHClipping (clipLeft clipRight value_inter_eq_retained_clip)
open CakeLowerLocalH (LocalPartition pieceValue unnormalized)
open CakeRigidBlocks (bandMass)
open FairDivision.Cake.CumulativeLimits (Normalized)
open BalancedFairDivision.Addendum.CakePrefixGeometry (Meets prefixExtras)

private noncomputable def point (block : HBlock) (copy : Fin 2) (x : Point) : Point :=
  ⟨physical copy block.left block.right x, by
    have hw := sub_nonneg.mpr block.ordered.le
    have h0 := mul_nonneg hw x.property.1
    have h1 := mul_le_mul_of_nonneg_left x.property.2 hw
    rw [mul_one] at h1
    unfold physical
    split <;> constructor <;> linarith [block.inside_left, block.inside_right]⟩

private theorem point_in_block (block : HBlock) (copy : Fin 2) (x : Point) :
    (point block copy x : ℝ) ∈ Icc block.left block.right := by
  have hw := sub_nonneg.mpr block.ordered.le
  have h0 := mul_nonneg hw x.property.1
  have h1 := mul_le_mul_of_nonneg_left x.property.2 hw
  rw [mul_one] at h1
  change physical copy block.left block.right x ∈ Icc block.left block.right
  unfold physical
  split <;> constructor <;> linarith

private noncomputable def scale (a : Fin 4) : ℝ := if a = 1 then 1 + 3 * bandMass else 1

private theorem scale_pos (a : Fin 4) : 0 < scale a := by
  unfold scale
  split <;> norm_num [bandMass]

section

variable (fixed : FixedCopies) (f : LocalCdfs)
  (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
  (fn : ∀ row, Normalized (f row)) (copy : Fin 2)


/-- The ledger's physical interval value, scaled back to the manuscript's raw H CDF.
    Constancy of the band CDF on H is the only B-side input. -/
theorem scaled_H_interval
    (band_flat : ∀ x y : Point, (x : ℝ) ∈ (Icc (fixed.block copy).left (fixed.block copy).right) → (y : ℝ) ∈ (Icc (fixed.block copy).left (fixed.block copy).right) → fixed.band copy x = fixed.band copy y)
    (a : Fin 4) (x y : Point) (hxy : x ≤ y) :
    (if a = 1 then 1 + 3 * bandMass else 1) *
      ((profile16 (fixed.profile f fc fm fn)) (agentEquiv (copy, .inl a))).measure.real ((physical copy (fixed.block copy).left (fixed.block copy).right) '' Icc (x : ℝ) (y : ℝ)) =
      f (copy, a) y - f (copy, a) x := by
  change scale a * _ = _
  let X := point (fixed.block copy) copy x
  let Y := point (fixed.block copy) copy y
  let V := fixed.profile f fc fm fn (copy, .inl a)
  have hw : 0 < (fixed.block copy).right - (fixed.block copy).left :=
    sub_pos.mpr (fixed.block copy).ordered
  have hval (s t : Point) (hst : s ≤ t) :
      V.value s t = fixed.cdf f copy a t - fixed.cdf f copy a s := by
    have h := V.value_add s.property.1 (show (s : ℝ) ≤ (t : ℝ) from hst)
    change (fixed.profile f fc fm fn (copy, .inl a)).value 0 s + V.value s t =
      (fixed.profile f fc fm fn (copy, .inl a)).value 0 t at h
    rw [fixed.profile_cumulative, fixed.profile_cumulative] at h
    linarith
  have hs (z : Point) : scale a * fixed.cdf f copy a z =
      (fixed.block copy).cdf copy (f (copy, a)) z +
        (if a = 1 then 3 * bandMass else 0) * fixed.band copy z := by
    let m : ℝ := if a = 1 then 3 * bandMass else 0
    have hm : scale a = 1 + m := by
      by_cases ha : a = 1 <;> simp [scale, m, ha]
    change scale a * (((fixed.block copy).cdf copy (f (copy, a)) z +
      m * fixed.band copy z) / (1 + m)) = (fixed.block copy).cdf copy (f (copy, a)) z +
        m * fixed.band copy z
    rw [← hm]
    field_simp [(scale_pos a).ne']
  have same : fixed.band copy X = fixed.band copy Y :=
    band_flat X Y (point_in_block _ _ _) (point_in_block _ _ _)
  have hX : (fixed.block copy).coordinate copy X = x :=
    (fixed.block copy).coordinate_physical copy x
  have hY : (fixed.block copy).coordinate copy Y = y :=
    (fixed.block copy).coordinate_physical copy y
  rw [profile16_at]
  let phys := physical copy (fixed.block copy).left (fixed.block copy).right
  change scale a * V.measure.real (phys '' Icc (x : ℝ) (y : ℝ)) = _
  by_cases hc : copy = 0
  · have form : phys = fun z => (fixed.block copy).left +
        ((fixed.block copy).right - (fixed.block copy).left) * z := by
      funext z
      exact ite_eq_left hc
    have hp : Monotone phys := by
      rw [form]
      exact fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h hw.le) _
    have hpcont : Continuous phys := by rw [form]; fun_prop
    have him := hpcont.continuousOn.image_Icc_of_monotoneOn (show (x : ℝ) ≤ (y : ℝ) from hxy)
      (hp.monotoneOn _)
    have hXY : X ≤ Y := hp hxy
    rw [him]
    change scale a * V.value X Y = _
    rw [hval X Y hXY, mul_sub, hs, hs]
    simp only [HBlock.cdf, ite_eq_left hc, hX, hY, same]
    ring
  · have form : phys = fun z => (fixed.block copy).right -
        ((fixed.block copy).right - (fixed.block copy).left) * z := by
      funext z
      exact ite_eq_right hc
    have hp : Antitone phys := by
      rw [form]
      exact fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h hw.le) _
    have hpcont : Continuous phys := by rw [form]; fun_prop
    have him := hpcont.continuousOn.image_Icc_of_antitoneOn (show (x : ℝ) ≤ (y : ℝ) from hxy)
      (hp.antitoneOn _)
    have hYX : Y ≤ X := hp hxy
    rw [him]
    change scale a * V.value Y X = _
    rw [hval Y X hYX, mul_sub, hs, hs]
    simp only [HBlock.cdf, ite_eq_right hc, hX, hY, same]
    ring

variable {d : Division 16} (slots : OrderedSlots d)
  (part : LocalPartition d slots.left slots.right (physical copy (fixed.block copy).left (fixed.block copy).right)) (row : Fin 4 ↪ Fin 16)
  (row_eq : ∀ a, row a = agentEquiv (copy, .inl a))
  (cumulative : Fin 4 → ℝ → ℝ) (cdf_eq : ∀ a (x : Point), cumulative a x = f (copy, a) x)
  (band_flat : ∀ x y : Point, (x : ℝ) ∈ (Icc (fixed.block copy).left (fixed.block copy).right) → (y : ℝ) ∈ (Icc (fixed.block copy).left (fixed.block copy).right) → fixed.band copy x = fixed.band copy y)
  (image_eq : ∀ p : Fin 4, part.cut p.castSucc < part.cut p.succ →
    (physical copy (fixed.block copy).left (fixed.block copy).right) '' Icc (part.cut p.castSucc) (part.cut p.succ) =
      Icc (clipLeft slots (fixed.block copy).left (part.owner p, part.retained (part.owner p)))
        (clipRight slots (fixed.block copy).right (part.owner p, part.retained (part.owner p))))
  (hac : ∀ i, (profile16 (fixed.profile f fc fm fn) i).measure ≪ (volume : Measure ℝ))
  {extent : ℝ} (right_le : (fixed.block copy).right ≤ extent)
  (clean : ∀ s ∈ prefixExtras slots.left slots.right extent part.retained,
    ¬ Meets (slots.left s) (slots.right s) (fixed.block copy).left (fixed.block copy).right)

include fc fm fn row_eq cdf_eq band_flat image_eq hac right_le clean in
private theorem piece_restricted (a p : Fin 4) (hp : part.cut p.castSucc < part.cut p.succ) :
    pieceValue cumulative part.cut a p = scale a * ((profile16 (fixed.profile f fc fm fn)) (row a)).measure.real (d (part.owner p) ∩ (Icc (fixed.block copy).left (fixed.block copy).right)) := by
  have interval (i : Fin 5) : part.cut i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, (part.ordered (Fin.le_last i)).trans part.end_le⟩
    rw [← part.zero]
    exact part.ordered (Fin.zero_le i)
  let x : Point := ⟨part.cut p.castSucc, interval _⟩
  let y : Point := ⟨part.cut p.succ, interval _⟩
  have he := scaled_H_interval fixed f fc fm fn copy band_flat a x y hp.le
  rw [value_inter_eq_retained_clip slots part.retained (fixed.block copy).inside_left
    right_le clean hac (row a) (part.owner p), ← image_eq p hp, row_eq]
  change cumulative a y - cumulative a x = _
  rw [cdf_eq a y, cdf_eq a x]
  exact he.symm

include fc fm fn row_eq cdf_eq band_flat image_eq hac right_le clean in
/-- The inequality required by `LocalExtraction.lower`, including the padded F segment. -/
theorem local_lower (a p : Fin 4) :
    pieceValue cumulative part.cut a p ≤ unnormalized (profile16 (fixed.profile f fc fm fn)) d row a (part.owner p) := by
  change _ ≤ scale a * ((profile16 (fixed.profile f fc fm fn)) (row a)).measure.real (d (part.owner p))
  by_cases hp : part.cut p.castSucc < part.cut p.succ
  · rw [piece_restricted fixed f fc fm fn copy slots part row row_eq cumulative cdf_eq band_flat
      image_eq hac right_le clean a p hp]
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (scale_pos a).le
  · have he : part.cut p.castSucc = part.cut p.succ :=
      le_antisymm (part.ordered (Fin.castSucc_le_succ p)) (le_of_not_gt hp)
    simp only [pieceValue, he, sub_self]
    exact mul_nonneg (scale_pos a).le ENNReal.toReal_nonneg

private theorem restriction_value {v : Valuation} {A S : Set ℝ}
    (hS : MeasurableSet S) (hfull : v.measure S = 1) :
    v.measure.real (A ∩ S) = v.measure.real A := by
  have hnull : v.measure Sᶜ = 0 := by
    rw [measure_compl hS (measure_ne_top _ _), hfull, measure_univ, tsub_self]
  simp only [Measure.real, measure_inter_conull hnull]

private theorem restriction_value_of_union {v : Valuation} {A S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hfull : v.measure (S ∪ T) = 1)
    (hzero : v.measure (A ∩ T) = 0) : v.measure.real (A ∩ S) = v.measure.real A := by
  rw [← restriction_value (A := A) (hS.union hT) hfull, inter_union_distrib_left]
  apply le_antisymm (measureReal_mono subset_union_left)
  exact (measureReal_union_le _ _).trans_eq (by simp [Measure.real, hzero])

include fc fm fn row_eq cdf_eq band_flat image_eq hac right_le clean in
/-- `TakesH.own_value`: row 2's own share meets no valued B band in positive mass.
    The other three rows are supported entirely on H. -/
theorem own_value_in_H (dest : Equiv.Perm (Fin 4)) (owns : ∀ a, part.owner (dest a) = row a)
    (positive : ∀ p : Fin 4, part.cut p.castSucc < part.cut p.succ)
    (h_only : ∀ a, a ≠ 1 → ((profile16 (fixed.profile f fc fm fn)) (row a)).measure (Icc (fixed.block copy).left (fixed.block copy).right) = 1)
    (bSupport : Set ℝ) (b_meas : MeasurableSet bSupport)
    (mixed_full : ((profile16 (fixed.profile f fc fm fn)) (row 1)).measure ((Icc (fixed.block copy).left (fixed.block copy).right) ∪ bSupport) = 1)
    (mixed_no_B : ((profile16 (fixed.profile f fc fm fn)) (row 1)).measure (d (row 1) ∩ bSupport) = 0) (a : Fin 4) :
    unnormalized (profile16 (fixed.profile f fc fm fn)) d row a (row a) = pieceValue cumulative part.cut a (dest a) := by
  rw [piece_restricted fixed f fc fm fn copy slots part row row_eq cumulative cdf_eq band_flat
    image_eq hac right_le clean a (dest a) (positive _), owns a]
  change scale a * ((profile16 (fixed.profile f fc fm fn)) (row a)).measure.real (d (row a)) =
    scale a * ((profile16 (fixed.profile f fc fm fn)) (row a)).measure.real (d (row a) ∩ (Icc (fixed.block copy).left (fixed.block copy).right))
  congr 1
  by_cases ha : a = 1
  · subst a
    exact (restriction_value_of_union measurableSet_Icc b_meas mixed_full mixed_no_B).symm
  · exact (restriction_value measurableSet_Icc (h_only a ha)).symm

include fc fm fn row_eq cdf_eq band_flat image_eq hac right_le clean in
/-- `TakesB.own_value`: only the three H-only rows have an owning segment in H. -/
theorem own_value_in_B (dest : Equiv.Perm (Fin 4)) (dest_two : dest 1 = 3)
    (owns : ∀ a, a ≠ 1 → part.owner (dest a) = row a)
    (positive : ∀ p : Fin 4, p ≠ 3 → part.cut p.castSucc < part.cut p.succ)
    (h_only : ∀ a, a ≠ 1 → ((profile16 (fixed.profile f fc fm fn)) (row a)).measure (Icc (fixed.block copy).left (fixed.block copy).right) = 1) (a : Fin 4) (ha : a ≠ 1) :
    unnormalized (profile16 (fixed.profile f fc fm fn)) d row a (row a) = pieceValue cumulative part.cut a (dest a) := by
  have hdest : dest a ≠ 3 := fun h => ha (dest.injective (h.trans dest_two.symm))
  rw [piece_restricted fixed f fc fm fn copy slots part row row_eq cumulative cdf_eq band_flat
    image_eq hac right_le clean a (dest a) (positive _ hdest), owns a ha]
  change scale a * ((profile16 (fixed.profile f fc fm fn)) (row a)).measure.real (d (row a)) =
    scale a * ((profile16 (fixed.profile f fc fm fn)) (row a)).measure.real (d (row a) ∩ (Icc (fixed.block copy).left (fixed.block copy).right))
  rw [restriction_value measurableSet_Icc (h_only a ha)]

end



section Prefix

open CakeLowerPrefixSupport
open FairDivision.Cake.CumulativeLimits (SlopeBounds)

variable {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
  (f : LocalCdfs) (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
  (fn : ∀ row, Normalized (f row)) (copy : Fin 2)
  {d : Division 16} (slots : OrderedSlots d)
  (part : LocalPartition d slots.left slots.right
    (physical copy (blockAt positive full copy 0).left (blockAt positive full copy 0).right))
  (cumulative : Fin 4 → ℝ → ℝ) (cdf_eq : ∀ a (x : Point), cumulative a x = f (copy, a) x)
  (image_eq : ∀ p : Fin 4, part.cut p.castSucc < part.cut p.succ →
    physical copy (blockAt positive full copy 0).left (blockAt positive full copy 0).right ''
      Icc (part.cut p.castSucc) (part.cut p.succ) =
    Icc (clipLeft slots (blockAt positive full copy 0).left (part.owner p, part.retained (part.owner p)))
      (clipRight slots (blockAt positive full copy 0).right (part.owner p, part.retained (part.owner p))))
  {lower upper : ℝ} (hlower : 0 ≤ lower) (hslope : ∀ row, SlopeBounds lower upper (f row))
  (clean : ∀ s ∈ prefixExtras slots.left slots.right extent part.retained,
    ¬ Meets (slots.left s) (slots.right s) (blockAt positive full copy 0).left
      (blockAt positive full copy 0).right)

private theorem prefix_H_right : (blockAt positive full copy 0).right ≤ extent :=
  (copySupport_subset_prefix positive copy (blockAt_subset_copy positive full copy 0
    (show (blockAt positive full copy 0).right ∈ region (blockAt positive full copy 0) from
      ⟨(blockAt positive full copy 0).ordered.le, le_rfl⟩))).2

include fc fm fn cdf_eq image_eq hlower hslope clean in
/-- `LocalExtraction.lower` for the actual prefix profile. -/
theorem prefix_local_lower (a p : Fin 4) :
    pieceValue cumulative part.cut a p ≤
      unnormalized (profile16 ((FixedCopies.prefix positive full).profile f fc fm fn)) d
        (rowEmbedding copy) a (part.owner p) :=
  local_lower (FixedCopies.prefix positive full) f fc fm fn copy slots part (rowEmbedding copy)
    (fun _ => rfl) cumulative cdf_eq (prefix_band_flat positive full copy) image_eq
    (profile16_ac positive full f fc fm fn hlower hslope) (prefix_H_right positive full copy) clean a p

include fc fm fn cdf_eq image_eq hlower hslope clean in
/-- `TakesH.own_value` for the actual prefix profile. The B geometry supplies only
    that this mixed row's share receives no positive value in its B block. -/
theorem prefix_own_value_in_H (dest : Equiv.Perm (Fin 4))
    (owns : ∀ a, part.owner (dest a) = rowEmbedding copy a)
    (positivePieces : ∀ p : Fin 4, part.cut p.castSucc < part.cut p.succ)
    (mixed_no_B : (profile16 ((FixedCopies.prefix positive full).profile f fc fm fn)
      (rowEmbedding copy 1)).measure (d (rowEmbedding copy 1) ∩ region (blockAt positive full copy 2)) = 0)
    (a : Fin 4) :
    unnormalized (profile16 ((FixedCopies.prefix positive full).profile f fc fm fn)) d
      (rowEmbedding copy) a (rowEmbedding copy a) = pieceValue cumulative part.cut a (dest a) := by
  let bands := ⋃ k : Fin 3, region (bandAt positive full copy k)
  have hbands : MeasurableSet bands := MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hsub : bands ⊆ region (blockAt positive full copy 2) :=
    iUnion_subset (bandAt_subset positive full copy)
  refine own_value_in_H (FixedCopies.prefix positive full) f fc fm fn copy slots part
    (rowEmbedding copy) (fun _ => rfl) cumulative cdf_eq (prefix_band_flat positive full copy)
    image_eq (profile16_ac positive full f fc fm fn hlower hslope) (prefix_H_right positive full copy)
    clean dest owns positivePieces (profile16_h_only_full positive full f fc fm fn copy)
    bands hbands ?_ (measure_mono_null (inter_subset_inter_right _ hsub) mixed_no_B) a
  change (profile16 ((FixedCopies.prefix positive full).profile f fc fm fn)
    (agentEquiv (copy, .inl 1))).measure (region (blockAt positive full copy 0) ∪ bands) = 1
  have h := profile16_support positive full f fc fm fn (copy, .inl 1)
  change (profile16 ((FixedCopies.prefix positive full).profile f fc fm fn)
    (agentEquiv (copy, .inl 1))).measure
      (region (blockAt positive full copy 0) ∪ if (1 : Fin 4) = 1 then bands else ∅) = 1 at h
  rw [ite_eq_left rfl] at h
  exact h

include fc fm fn cdf_eq image_eq hlower hslope clean in
/-- `TakesB.own_value` for the actual prefix profile. -/
theorem prefix_own_value_in_B (dest : Equiv.Perm (Fin 4)) (dest_two : dest 1 = 3)
    (owns : ∀ a, a ≠ 1 → part.owner (dest a) = rowEmbedding copy a)
    (positivePieces : ∀ p : Fin 4, p ≠ 3 → part.cut p.castSucc < part.cut p.succ)
    (a : Fin 4) (ha : a ≠ 1) :
    unnormalized (profile16 ((FixedCopies.prefix positive full).profile f fc fm fn)) d
      (rowEmbedding copy) a (rowEmbedding copy a) = pieceValue cumulative part.cut a (dest a) :=
  own_value_in_B (FixedCopies.prefix positive full) f fc fm fn copy slots part (rowEmbedding copy)
    (fun _ => rfl) cumulative cdf_eq (prefix_band_flat positive full copy) image_eq
    (profile16_ac positive full f fc fm fn hlower hslope) (prefix_H_right positive full copy) clean
    dest dest_two owns positivePieces (profile16_h_only_full positive full f fc fm fn copy) a ha

end Prefix


end FairDivision.BF.Addendum.CakeLowerHMeasureTransport
