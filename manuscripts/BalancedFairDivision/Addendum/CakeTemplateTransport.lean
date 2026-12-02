import BalancedFairDivision.Addendum.CakePhysicalPieces
import BalancedFairDivision.Addendum.CakeTemplateClipping
import Mathlib.Tactic.Linarith

/-! Affine transport of the two unit slots of the cake-identical template.

The continuity results apply to fixed finite label assignments. They do not construct a map
on the cyclic join or prove compatibility across its simplex identifications.
-/

open Set MeasureTheory
open scoped ENNReal BigOperators symmDiff

namespace BalancedFairDivision.Addendum.CakeTemplateTransport

open CakePhysicalPieces

abbrev PhysicalEndpoints := {ends : Endpoints // Ordered ends}

def unitClip (start point : ℝ) : ℝ := min 1 (max 0 (point - start))

theorem unitClip_mem (start point : ℝ) : unitClip start point ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem unitClip_mono (start : ℝ) : Monotone (unitClip start) := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

theorem unitClip_eq_sub {start point : ℝ} (hp : point ∈ Icc start (start + 1)) :
    unitClip start point = point - start := by
  have hlo : 0 ≤ point - start := sub_nonneg.mpr hp.1
  have hhi : point - start ≤ 1 := by linarith [hp.2]
  simp [unitClip, max_eq_right hlo, min_eq_right hhi]

def transportPoint (start lo hi point : ℝ) : ℝ := lo + (hi - lo) * unitClip start point

theorem transportPoint_mono (start : ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    Monotone (transportPoint start lo hi) := fun _ _ hp =>
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (unitClip_mono start hp) (sub_nonneg.mpr h))

theorem transportPoint_mem (start point : ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    transportPoint start lo hi point ∈ Icc lo hi := by
  have hlen := sub_nonneg.mpr h
  have hp := unitClip_mem start point
  unfold transportPoint
  constructor
  · linarith [mul_nonneg hlen hp.1]
  · linarith [mul_le_mul_of_nonneg_left hp.2 hlen]

def transportedEnds (left right : ℝ) (h : left ≤ right) (ends : PhysicalEndpoints) :
    PhysicalEndpoints := by
  rcases ends with ⟨⟨lo, mid, next, hi⟩, hzero, hfirst, hgap, hsecond, hone⟩
  let first := transportPoint 0 lo mid
  let second := transportPoint 2 next hi
  exact ⟨(first left, first right, second left, second right),
    hzero.trans (transportPoint_mem 0 left hfirst).1,
    transportPoint_mono 0 hfirst h,
    (transportPoint_mem 0 right hfirst).2.trans (hgap.trans (transportPoint_mem 2 left hsecond).1),
    transportPoint_mono 2 hsecond h, (transportPoint_mem 2 right hsecond).2.trans hone⟩

noncomputable def transportedPiece (left right : ℝ) (h : left ≤ right)
    (ends : PhysicalEndpoints) : Piece := piece (transportedEnds left right h ends)

theorem continuous_transportedEnds_family {X : Type*} [TopologicalSpace X]
    {left right : X → ℝ} {ends : X → PhysicalEndpoints}
    (hleft : Continuous left) (hright : Continuous right) (hends : Continuous ends)
    (proper : ∀ parameter, left parameter ≤ right parameter) :
    Continuous (fun parameter => transportedEnds (left parameter) (right parameter)
      (proper parameter) (ends parameter)) := by
  apply Continuous.subtype_mk
  change Continuous (fun parameter : X =>
    (transportPoint 0 (ends parameter).val.1 (ends parameter).val.2.1 (left parameter),
      transportPoint 0 (ends parameter).val.1 (ends parameter).val.2.1 (right parameter),
      transportPoint 2 (ends parameter).val.2.2.1 (ends parameter).val.2.2.2 (left parameter),
      transportPoint 2 (ends parameter).val.2.2.1 (ends parameter).val.2.2.2 (right parameter)))
  unfold transportPoint unitClip
  fun_prop

theorem continuous_transportedEnds (left right : ℝ) (h : left ≤ right) :
    Continuous (transportedEnds left right h) :=
  continuous_transportedEnds_family continuous_const continuous_const continuous_id (fun _ => h)

theorem continuous_transportedPiece (left right : ℝ) (h : left ≤ right) :
    Continuous (transportedPiece left right h) :=
  continuous_piece.comp (continuous_transportedEnds left right h)

theorem transportPoint_affine {start point : ℝ} (lo hi : ℝ)
    (hp : point ∈ Icc start (start + 1)) :
    transportPoint start lo hi point = lo + (hi - lo) * (point - start) := by
  rw [transportPoint, unitClip_eq_sub hp]

theorem transportPoint_collapsed (start lo point : ℝ) : transportPoint start lo lo point = lo := by
  simp [transportPoint]

theorem continuous_transportPoint (start lo hi : ℝ) :
    Continuous (transportPoint start lo hi) := by
  unfold transportPoint unitClip
  fun_prop

private theorem transportPoint_eq_left {start lo hi point : ℝ} (h : point ≤ start) :
    transportPoint start lo hi point = lo := by
  simp [transportPoint, unitClip, max_eq_left (sub_nonpos.mpr h)]

private theorem transportPoint_eq_right {start lo hi point : ℝ} (h : start + 1 ≤ point) :
    transportPoint start lo hi point = hi := by
  have hshift : 1 ≤ point - start := by linarith
  rw [transportPoint, unitClip, min_eq_left (hshift.trans (le_max_right _ _)), mul_one]
  ring

abbrev slotInterval (start lo hi left right : ℝ) : Set ℝ :=
  Icc (transportPoint start lo hi left) (transportPoint start lo hi right)

theorem image_interval {start lo hi left right : ℝ} (hparent : lo ≤ hi) (h : left ≤ right) :
    transportPoint start lo hi '' Icc left right = slotInterval start lo hi left right :=
  (continuous_transportPoint start lo hi).continuousOn.image_Icc_of_monotoneOn h
    ((transportPoint_mono start hparent).monotoneOn _)

theorem image_clip_ae {start lo hi left right : ℝ} (hparent : lo ≤ hi) (h : left ≤ right) :
    transportPoint start lo hi '' (Icc left right ∩ Icc start (start + 1)) =ᵐ[volume]
      slotInterval start lo hi left right := by
  rw [FairDivision.BF.Addendum.CakeTemplateClipping.clip_interval]
  by_cases hclip : max left start ≤ min right (start + 1)
  · rw [image_interval hparent hclip]
    have hlo : transportPoint start lo hi (max left start) =
        transportPoint start lo hi left := by
      rcases le_total start left with hstay | hmove
      · rw [max_eq_left hstay]
      · rw [max_eq_right hmove, transportPoint_eq_left le_rfl, transportPoint_eq_left hmove]
    have hhi : transportPoint start lo hi (min right (start + 1)) =
        transportPoint start lo hi right := by
      rcases le_total right (start + 1) with hstay | hmove
      · rw [min_eq_left hstay]
      · rw [min_eq_right hmove, transportPoint_eq_right le_rfl, transportPoint_eq_right hmove]
    simp only [slotInterval, hlo, hhi]
    exact Filter.EventuallyEq.rfl
  · rw [Icc_eq_empty hclip, image_empty]
    refine (ae_eq_empty.mpr ?_).symm
    have hout : right < start ∨ start + 1 < left := by
      by_contra! hin
      apply hclip
      exact max_le (le_min h hin.2) (le_min hin.1 (by linarith))
    rcases hout with hbefore | hafter
    · simp only [slotInterval, transportPoint_eq_left (h.trans hbefore.le),
        transportPoint_eq_left hbefore.le, Icc_self, measure_singleton]
    · simp only [slotInterval, transportPoint_eq_right hafter.le,
        transportPoint_eq_right (hafter.le.trans h), Icc_self, measure_singleton]

abbrev transportedSet (left right : ℝ) (h : left ≤ right) (ends : PhysicalEndpoints) : Set ℝ :=
  endpointSet (transportedEnds left right h ends).val

private theorem union_slot {count : ℕ} {left right : Fin count → ℝ} {start lo hi : ℝ}
    (hparent : lo ≤ hi) (proper : ∀ index, left index ≤ right index)
    (covers : Icc start (start + 1) ⊆ ⋃ index, Icc (left index) (right index)) :
    (⋃ index, slotInterval start lo hi (left index) (right index)) = Icc lo hi := by
  apply subset_antisymm
  · intro point hp
    obtain ⟨index, hp⟩ := mem_iUnion.mp hp
    exact ⟨(transportPoint_mem start (left index) hparent).1.trans hp.1,
      hp.2.trans (transportPoint_mem start (right index) hparent).2⟩
  · have himage : transportPoint start lo hi '' Icc start (start + 1) = Icc lo hi := by
      rw [image_interval hparent (by linarith), slotInterval,
        transportPoint_eq_left le_rfl, transportPoint_eq_right le_rfl]
    intro point hp
    obtain ⟨source, hsource, rfl⟩ := (himage.symm ▸ hp)
    obtain ⟨index, hindex⟩ := mem_iUnion.mp (covers hsource)
    exact mem_iUnion.mpr ⟨index, image_interval hparent (proper index) ▸ ⟨source, hindex, rfl⟩⟩

theorem transportedSet_union {count : ℕ} {left right : Fin count → ℝ}
    (proper : ∀ index, left index ≤ right index)
    (covers : Icc (0 : ℝ) 1 ∪ Icc 2 3 ⊆ ⋃ index, Icc (left index) (right index))
    (ends : PhysicalEndpoints) :
    (⋃ index, transportedSet (left index) (right index) (proper index) ends) =
      endpointSet ends.val := by
  have hfirst : (⋃ index, slotInterval 0 ends.val.1 ends.val.2.1 (left index) (right index)) =
      Icc ends.val.1 ends.val.2.1 :=
    union_slot ends.property.2.1 proper (by simpa using subset_union_left.trans covers)
  have hsecond :
      (⋃ index, slotInterval 2 ends.val.2.2.1 ends.val.2.2.2 (left index) (right index)) =
        Icc ends.val.2.2.1 ends.val.2.2.2 :=
    union_slot ends.property.2.2.2.1 proper (by norm_num; exact subset_union_right.trans covers)
  change (⋃ index, slotInterval 0 ends.val.1 ends.val.2.1 (left index) (right index) ∪
    slotInterval 2 ends.val.2.2.1 ends.val.2.2.2 (left index) (right index)) = _
  rw [endpointSet, ← hfirst, ← hsecond]
  ext point
  simp only [mem_iUnion, mem_union, exists_or]

private theorem interval_aedisjoint {left right next last : ℝ} (h : right ≤ next) :
    AEDisjoint volume (Icc left right) (Icc next last) := by
  apply measure_mono_null (t := {right}) _ (measure_singleton right)
  intro point hp
  exact mem_singleton_iff.mpr (le_antisymm hp.1.2 (h.trans hp.2.1))

theorem transportedSet_pairwise_aedisjoint {count : ℕ} {left right : Fin count → ℝ}
    (proper : ∀ index, left index ≤ right index)
    (ordered : ∀ ⦃first second⦄, first < second → right first ≤ left second)
    (ends : PhysicalEndpoints) : Pairwise (fun first second =>
      AEDisjoint volume (transportedSet (left first) (right first) (proper first) ends)
        (transportedSet (left second) (right second) (proper second) ends)) := by
  let firstSlot := transportPoint 0 ends.val.1 ends.val.2.1
  let secondSlot := transportPoint 2 ends.val.2.2.1 ends.val.2.2.2
  have across (source target : ℝ) : firstSlot source ≤ secondSlot target :=
    (transportPoint_mem 0 source ends.property.2.1).2.trans
      (ends.property.2.2.1.trans (transportPoint_mem 2 target ends.property.2.2.2.1).1)
  have forward {first second : Fin count} (h : first < second) :
      AEDisjoint volume (transportedSet (left first) (right first) (proper first) ends)
        (transportedSet (left second) (right second) (proper second) ends) := by
    change AEDisjoint volume
      (Icc (firstSlot (left first)) (firstSlot (right first)) ∪
        Icc (secondSlot (left first)) (secondSlot (right first)))
      (Icc (firstSlot (left second)) (firstSlot (right second)) ∪
        Icc (secondSlot (left second)) (secondSlot (right second)))
    exact ((interval_aedisjoint (transportPoint_mono 0 ends.property.2.1 (ordered h))).union_right
      (interval_aedisjoint (across (right first) (left second)))).union_left
      ((interval_aedisjoint (across (right second) (left first))).symm.union_right
        (interval_aedisjoint (transportPoint_mono 2 ends.property.2.2.2.1 (ordered h))))
  intro first second hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact forward h
  · exact (forward h).symm

private theorem volume_Icc_ne_top (left right : ℝ) : volume (Icc left right) ≠ ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private theorem volume_cakeSet_ne_top (sets : CakeSet) : volume sets.val ≠ ∞ :=
  ne_top_of_le_ne_top (volume_Icc_ne_top 0 1) (measure_mono sets.property.2)

theorem volumeReal_endpointSet (ends : PhysicalEndpoints) :
    volume.real (endpointSet ends.val) = endpointLength ends.val := by
  rw [endpointSet, measureReal_union₀ measurableSet_Icc.nullMeasurableSet
    (interval_aedisjoint ends.property.2.2.1) (volume_Icc_ne_top ends.val.1 ends.val.2.1)
    (volume_Icc_ne_top ends.val.2.2.1 ends.val.2.2.2),
    Real.volume_real_Icc_of_le ends.property.2.1,
    Real.volume_real_Icc_of_le ends.property.2.2.2.1]
  rfl

theorem sum_transportedLength {count : ℕ} {left right : Fin count → ℝ}
    (proper : ∀ index, left index ≤ right index)
    (ordered : ∀ ⦃first second⦄, first < second → right first ≤ left second)
    (covers : Icc (0 : ℝ) 1 ∪ Icc 2 3 ⊆ ⋃ index, Icc (left index) (right index))
    (ends : PhysicalEndpoints) :
    (∑ index, endpointLength (transportedEnds (left index) (right index) (proper index) ends).val) =
      endpointLength ends.val := by
  let slices := fun index => transportedEnds (left index) (right index) (proper index) ends
  have hdisjoint := transportedSet_pairwise_aedisjoint proper ordered ends
  have hadd := measureReal_biUnion_finset₀ (s := (Finset.univ : Finset (Fin count)))
    (f := fun index => endpointSet (slices index).val) (μ := volume)
    (fun _ _ _ _ hne => hdisjoint hne)
    (fun index _ => (cakeSet (slices index)).property.1.nullMeasurableSet)
    (fun index _ => volume_cakeSet_ne_top (cakeSet (slices index)))
  simp only [Finset.mem_univ, iUnion_true, volumeReal_endpointSet] at hadd
  rw [show (⋃ index, endpointSet (slices index).val) = endpointSet ends.val from
    transportedSet_union proper covers ends, volumeReal_endpointSet] at hadd
  exact hadd.symm

private def cakeUnion (sets : CakeSet × CakeSet) : CakeSet :=
  ⟨sets.1.val ∪ sets.2.val, sets.1.property.1.union sets.2.property.1,
    union_subset sets.1.property.2 sets.2.property.2⟩

private theorem continuous_cakeUnion : Continuous cakeUnion := by
  have hLip : LipschitzWith 2 cakeUnion := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    have hfirst := measure_symmDiff_ne_top (volume_cakeSet_ne_top first.1)
      (volume_cakeSet_ne_top second.1)
    have hsecond := measure_symmDiff_ne_top (volume_cakeSet_ne_top first.2)
      (volume_cakeSet_ne_top second.2)
    calc
      dist (cakeUnion first) (cakeUnion second) ≤ dist first.1 second.1 + dist first.2 second.2 := by
        change volume.real ((first.1.val ∪ first.2.val) ∆ (second.1.val ∪ second.2.val)) ≤
          volume.real (first.1.val ∆ second.1.val) + volume.real (first.2.val ∆ second.2.val)
        exact (measureReal_mono Set.union_symmDiff_union_subset
          (measure_union_ne_top hfirst hsecond)).trans (measureReal_union_le _ _)
      _ ≤ (2 : ℝ) * dist first second := by
        rw [Prod.dist_eq, two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
  exact hLip.continuous

private def finsetCakeUnion {count : ℕ} (indices : Finset (Fin count))
    (slices : Fin count → CakeSet) : CakeSet :=
  ⟨⋃ index ∈ indices, (slices index).val,
    MeasurableSet.iUnion fun index => MeasurableSet.iUnion fun _ => (slices index).property.1,
    by
      intro point hp
      obtain ⟨index, hindex⟩ := mem_iUnion.mp hp
      obtain ⟨_, hpoint⟩ := mem_iUnion.mp hindex
      exact (slices index).property.2 hpoint⟩

private theorem continuous_finsetCakeUnion {X : Type*} [TopologicalSpace X] {count : ℕ}
    (indices : Finset (Fin count)) {slices : Fin count → X → CakeSet}
    (hslices : ∀ index, Continuous (slices index)) :
    Continuous (fun parameter => finsetCakeUnion indices (fun index => slices index parameter)) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
      let emptyCake : CakeSet := ⟨∅, MeasurableSet.empty, empty_subset _⟩
      have heq : (fun parameter => finsetCakeUnion ∅ (fun index => slices index parameter)) =
          fun _ => emptyCake := by
        funext parameter
        apply Subtype.ext
        simp [finsetCakeUnion, emptyCake]
      rw [heq]
      exact continuous_const
  | @insert index indices _ ih =>
      have heq : (fun parameter => finsetCakeUnion (insert index indices)
          (fun slot => slices slot parameter)) = fun parameter =>
          cakeUnion (slices index parameter,
            finsetCakeUnion indices (fun slot => slices slot parameter)) := by
        funext parameter
        apply Subtype.ext
        ext point
        simp only [finsetCakeUnion, cakeUnion, mem_iUnion, mem_union, exists_prop, Finset.mem_insert]
        constructor
        · rintro ⟨slot, hslot | hslot, hp⟩
          · exact Or.inl (hslot ▸ hp)
          · exact Or.inr ⟨slot, hslot, hp⟩
        · rintro (hp | ⟨slot, hslot, hp⟩)
          · exact ⟨index, Or.inl rfl, hp⟩
          · exact ⟨slot, Or.inr hslot, hp⟩
      rw [heq]
      exact continuous_cakeUnion.comp ((hslices index).prodMk ih)

def transportedLabelCakeSet {count labels : ℕ} {left right : Fin count → ℝ}
    (label : Fin count → Fin labels) (agent : Fin labels)
    (proper : ∀ index, left index ≤ right index) (ends : PhysicalEndpoints) : CakeSet :=
  finsetCakeUnion (Finset.univ.filter fun index => label index = agent) fun index =>
    cakeSet (transportedEnds (left index) (right index) (proper index) ends)

noncomputable def transportedLabelPiece {count labels : ℕ} {left right : Fin count → ℝ}
    (label : Fin count → Fin labels) (agent : Fin labels)
    (proper : ∀ index, left index ≤ right index) (ends : PhysicalEndpoints) : Piece :=
  SeparationQuotient.mk (transportedLabelCakeSet label agent proper ends)

theorem continuous_transportedLabelPiece {X : Type*} [TopologicalSpace X] {count labels : ℕ}
    {left right : Fin count → X → ℝ} {ends : X → PhysicalEndpoints}
    (label : Fin count → Fin labels) (agent : Fin labels)
    (hleft : ∀ index, Continuous (left index)) (hright : ∀ index, Continuous (right index))
    (hends : Continuous ends) (proper : ∀ index parameter, left index parameter ≤ right index parameter) :
    Continuous (fun parameter => transportedLabelPiece label agent
      (fun index => proper index parameter) (ends parameter)) := by
  apply SeparationQuotient.continuous_mk.comp
  apply continuous_finsetCakeUnion
  intro index
  apply SeparationQuotient.isInducing_mk.continuous_iff.mpr
  exact continuous_piece.comp
    (continuous_transportedEnds_family (hleft index) (hright index) hends (proper index))

theorem transportedLabel_partition {count labels : ℕ} {left right : Fin count → ℝ}
    (label : Fin count → Fin labels) (proper : ∀ index, left index ≤ right index)
    (ordered : ∀ ⦃first second⦄, first < second → right first ≤ left second)
    (covers : Icc (0 : ℝ) 1 ∪ Icc 2 3 ⊆ ⋃ index, Icc (left index) (right index))
    (ends : PhysicalEndpoints) :
    (⋃ agent, (transportedLabelCakeSet label agent proper ends).val) = endpointSet ends.val ∧
      Pairwise (fun first second => AEDisjoint volume
        (transportedLabelCakeSet label first proper ends).val
        (transportedLabelCakeSet label second proper ends).val) := by
  let slices := fun index => transportedSet (left index) (right index) (proper index) ends
  have hlabel (agent : Fin labels) : (transportedLabelCakeSet label agent proper ends).val =
      ⋃ index, ⋃ _ : label index = agent, slices index := by
    ext point
    simp [transportedLabelCakeSet, finsetCakeUnion, slices, cakeSet]
  constructor
  · calc
      (⋃ agent, (transportedLabelCakeSet label agent proper ends).val) = ⋃ index, slices index := by
        ext point
        simp only [hlabel, mem_iUnion]
        constructor
        · rintro ⟨_, index, _, hp⟩
          exact ⟨index, hp⟩
        · rintro ⟨index, hp⟩
          exact ⟨label index, index, rfl, hp⟩
      _ = endpointSet ends.val := transportedSet_union proper covers ends
  · intro first second hne
    simp only [hlabel, AEDisjoint.iUnion_left_iff, AEDisjoint.iUnion_right_iff]
    intro source hsource target htarget
    exact transportedSet_pairwise_aedisjoint proper ordered ends (fun same => by
      subst target
      exact hne (htarget.symm.trans hsource))


end BalancedFairDivision.Addendum.CakeTemplateTransport
