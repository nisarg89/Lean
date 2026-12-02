import FairDivision.Cake.IntervalTemplates.JoinMap

namespace FairDivision.Cake.IntervalTemplates.JoinPartition

open FairDivision.Cake.IntervalTemplates.Transport FairDivision.Cake.IntervalTemplates.JoinMap FairDivision.Cake.PhysicalPieces Set MeasureTheory
open FairDivision.Cake.IntervalTemplates.Clipping
open scoped BigOperators Classical ENNReal

theorem selectedRight_le {left right selectedRight : ℝ} (proper : left ≤ right)
    (selected : selectedRight = left ∨ selectedRight = right) : selectedRight ≤ right := by
  rcases selected with h | h
  · exact h.trans_le proper
  · exact h.le

theorem transportPoint_lt_iff {start lo hi left right : ℝ}
  (hparent : lo ≤ hi) :
    transportPoint start lo hi left < transportPoint start lo hi right ↔
      lo < hi ∧ PositiveClip left right start (start + 1) := by
  have hclip : unitClip start left < unitClip start right ↔
      max left start < min right (start + 1) := by
    unfold unitClip
    constructor
    · intro h
      have below : max 0 (left - start) < 1 := by
        by_contra! hn
        rw [min_eq_left hn] at h
        exact (not_lt_of_ge (min_le_left _ _)) h
      rw [min_eq_right below.le] at h
      have above : 0 < right - start := by
        by_contra! hn
        rw [max_eq_left hn, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at h
        exact (not_lt_of_ge (le_max_left _ _)) h
      rw [max_eq_right above.le] at h
      have hleft := le_max_right 0 (left - start)
      have hright := h.trans_le (min_le_right 1 (right - start))
      exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
    · intro h
      have hsr := (le_max_right left start).trans_lt (h.trans_le (min_le_left _ _))
      have hlr := (le_max_left left start).trans_lt (h.trans_le (min_le_left _ _))
      have hls := (le_max_left left start).trans_lt (h.trans_le (min_le_right _ _))
      have above : 0 < right - start := by linarith
      rw [max_eq_right above.le]
      exact lt_min ((min_le_right _ _).trans_lt (max_lt (by norm_num) (by linarith)))
        ((min_le_right _ _).trans_lt (max_lt above (by linarith)))
  rw [PositiveClip, ← hclip]
  unfold transportPoint
  constructor
  · intro h
    have hstrict : lo < hi := by
      by_contra hn
      have : hi = lo := hparent.antisymm (le_of_not_gt hn) |>.symm
      subst hi
      simp at h
    refine ⟨hstrict, lt_of_not_ge fun hn => ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hparent)
    linarith only [h, hmul]
  · rintro ⟨hstrict, hclip⟩
    linarith only [mul_lt_mul_of_pos_left hclip (sub_pos.mpr hstrict)]


def selectedCakeSet {count : ℕ} (left right : Fin count → ℝ)
    (proper : ∀ index, left index ≤ right index) (ends : PhysicalEndpoints) : CakeSet :=
  transportedLabelCakeSet (fun _ : Fin count => (0 : Fin 1)) 0 proper ends

theorem selectedCakeSet_val {count : ℕ} (left right : Fin count → ℝ)
    (proper : ∀ index, left index ≤ right index) (ends : PhysicalEndpoints) :
    (selectedCakeSet left right proper ends).val =
      ⋃ index, transportedSet (left index) (right index) (proper index) ends := by
  change (⋃ index ∈ (Finset.univ.filter fun _ : Fin count => (0 : Fin 1) = 0),
    transportedSet (left index) (right index) (proper index) ends) = _
  simp

theorem transportedSet_self_null (left : ℝ) (ends : PhysicalEndpoints) :
    volume (transportedSet left left le_rfl ends) = 0 := by
  change volume (Icc _ _ ∪ Icc _ _) = 0
  rw [measure_union_null_iff]
  simp [transportedEnds]

theorem selectedCakeSet_partition {Label : Type*} [Fintype Label] {count : ℕ}
    {left right : Fin count → ℝ} {selected : Label → Fin count → ℝ}
    (owner : Fin count → Label) (proper : ∀ index, left index ≤ right index)
    (selectedProper : ∀ label index, left index ≤ selected label index)
    (own : ∀ index, selected (owner index) index = right index)
    (other : ∀ label index, label ≠ owner index → selected label index = left index)
    (ordered : ∀ ⦃first second⦄, first < second → right first ≤ left second)
    (covers : Icc (0 : ℝ) 1 ∪ Icc 2 3 ⊆ ⋃ index, Icc (left index) (right index))
    (ends : PhysicalEndpoints) :
    (⋃ label, (selectedCakeSet left (selected label) (selectedProper label) ends).val) =
      endpointSet ends.val ∧
    Pairwise (fun first second => AEDisjoint volume
      (selectedCakeSet left (selected first) (selectedProper first) ends).val
      (selectedCakeSet left (selected second) (selectedProper second) ends).val) := by
  let full := fun index => transportedSet (left index) (right index) (proper index) ends
  let slice := fun label index =>
    transportedSet (left index) (selected label index) (selectedProper label index) ends
  have fullOwner (index : Fin count) : slice (owner index) index = full index := by
    simp only [slice, full, transportedSet, endpointSet, transportedEnds, own]
  have nullOther (label : Label) (index : Fin count) (hne : label ≠ owner index) :
      volume (slice label index) = 0 := by
    simpa only [slice, transportedSet, endpointSet, transportedEnds, other label index hne]
      using transportedSet_self_null (left index) ends
  have contained (label : Label) (index : Fin count) : slice label index ⊆ full index := by
    have upper : selected label index ≤ right index := by
      by_cases h : label = owner index
      · rw [h, own]
      · exact (other label index h).trans_le (proper index)
    change Icc _ _ ∪ Icc _ _ ⊆ Icc _ _ ∪ Icc _ _
    exact union_subset_union
      (Icc_subset_Icc le_rfl (transportPoint_mono 0 ends.property.2.1 upper))
      (Icc_subset_Icc le_rfl (transportPoint_mono 2 ends.property.2.2.2.1 upper))
  simp only [selectedCakeSet_val]
  change (⋃ label, ⋃ index, slice label index) = endpointSet ends.val ∧ _
  constructor
  · rw [← transportedSet_union proper covers ends]
    ext point
    simp only [mem_iUnion]
    exact ⟨fun ⟨label, index, h⟩ => ⟨index, contained label index h⟩,
      fun ⟨index, h⟩ => ⟨owner index, index, (fullOwner index).symm ▸ h⟩⟩
  · intro first second hne
    change AEDisjoint volume (⋃ index, slice first index) (⋃ index, slice second index)
    apply AEDisjoint.iUnion_left_iff.mpr
    intro source
    apply AEDisjoint.iUnion_right_iff.mpr
    intro target
    by_cases heq : source = target
    · subst target
      by_cases hfirst : first = owner source
      · exact measure_mono_null inter_subset_right
          (nullOther second source (fun hsecond => hne (hfirst.trans hsecond.symm)))
      · exact measure_mono_null inter_subset_left (nullOther first source hfirst)
    · exact (transportedSet_pairwise_aedisjoint proper ordered ends heq).mono
        (contained first source) (contained second target)


noncomputable section

variable {G : Type} [Fintype G] [Nonempty G] {N : ℕ}

def columnOwner (x : Source G N) (column : Fin N) : G :=
  if h : ∃ label, x.val column label ≠ 0 then Classical.choose h
  else Classical.choice inferInstance

theorem coordinate_eq_zero_of_ne_owner (x : Source G N) (column : Fin N) (label : G)
    (hne : label ≠ columnOwner x column) : x.val column label = 0 := by
  by_contra hn
  have hex : ∃ label, x.val column label ≠ 0 := ⟨label, hn⟩
  apply hne
  rw [columnOwner, dite_eq_left hex]
  exact x.property.2.1 column label (Classical.choose hex) hn (Classical.choose_spec hex)

theorem labelRight_owner (x : Source G N) (column : Fin N) :
    labelRight x column (columnOwner x column) = templateCut x (column.val + 1) := by
  by_cases hex : ∃ label, x.val column label ≠ 0
  · apply labelRight_eq_next
    simpa only [columnOwner, dite_eq_left hex] using Classical.choose_spec hex
  · have allZero (label : G) : x.val column label = 0 := by
      by_contra hn
      exact hex ⟨label, hn⟩
    rw [labelRight_eq_left _ _ _ (allZero _)]
    simp [templateCut, cut_succ, columnLength, allZero]

omit [Nonempty G] in
theorem labelRight_le_next (x : Source G N) (column : Fin N) (label : G) :
    labelRight x column label ≤ templateCut x (column.val + 1) := by
  apply selectedRight_le (templateCut_mono x (Nat.le_succ _))
  by_cases hz : x.val column label = 0
  · exact Or.inl (labelRight_eq_left x column label hz)
  · exact Or.inr (labelRight_eq_next x column label hz)

omit [Nonempty G] in
def physicalCakeSet (x : Source G N) (ends : PhysicalEndpoints) (label : G) : CakeSet :=
  selectedCakeSet (fun column => templateCut x column.val) (fun column => labelRight x column label)
    (fun column => templateCut_le_labelRight x column label) ends

omit [Nonempty G] in
theorem physicalPiece_eq_mk (x : Source G N) (ends : PhysicalEndpoints) (label : G) :
    physicalPiece x ends label = SeparationQuotient.mk (physicalCakeSet x ends label) := rfl

theorem physicalCakeSet_partition (x : Source G N) (ends : PhysicalEndpoints) :
    (⋃ label, (physicalCakeSet x ends label).val) = endpointSet ends.val ∧
      Pairwise (fun first second => AEDisjoint volume
        (physicalCakeSet x ends first).val (physicalCakeSet x ends second).val) := by
  apply selectedCakeSet_partition (columnOwner x) (fun index => templateCut_mono x (Nat.le_succ _))
    (fun label index => templateCut_le_labelRight x index label) (labelRight_owner x)
  · intro label index hne
    exact labelRight_eq_left x index label (coordinate_eq_zero_of_ne_owner x index label hne)
  · intro first second hlt
    exact templateCut_mono x (show first.val + 1 ≤ second.val from hlt)
  · exact (union_subset (Icc_subset_Icc le_rfl (by norm_num))
      (Icc_subset_Icc (by norm_num) le_rfl)).trans (templateCut_cover x)


def physicalSlotPoint (ends : PhysicalEndpoints) (slot : Fin 2) (point : ℝ) : ℝ :=
  if slot = 0 then transportPoint 0 ends.val.1 ends.val.2.1 point
  else transportPoint 2 ends.val.2.2.1 ends.val.2.2.2 point

private theorem physicalSlotPoint_mono (ends : PhysicalEndpoints) (slot : Fin 2) :
    Monotone (physicalSlotPoint ends slot) := by
  intro source target hle
  by_cases h : slot = 0
  · simpa only [physicalSlotPoint, h, ite_true] using
      (transportPoint_mono 0 ends.property.2.1 hle)
  · simpa only [physicalSlotPoint, h, ite_false] using
      (transportPoint_mono 2 ends.property.2.2.2.1 hle)

private theorem physicalSlotPoint_mem (ends : PhysicalEndpoints) (slot : Fin 2) (point : ℝ) :
    physicalSlotPoint ends slot point ∈ Icc (0 : ℝ) 1 := by
  by_cases h : slot = 0
  · have hmem := transportPoint_mem 0 point ends.property.2.1
    simpa only [physicalSlotPoint, h, ite_true] using
      (show transportPoint 0 ends.val.1 ends.val.2.1 point ∈ Icc (0 : ℝ) 1 from
        ⟨ends.property.1.trans hmem.1, hmem.2.trans
          (ends.property.2.2.1.trans (ends.property.2.2.2.1.trans ends.property.2.2.2.2))⟩)
  · have hmem := transportPoint_mem 2 point ends.property.2.2.2.1
    simpa only [physicalSlotPoint, h, ite_false] using
      (show transportPoint 2 ends.val.2.2.1 ends.val.2.2.2 point ∈ Icc (0 : ℝ) 1 from
        ⟨ends.property.1.trans (ends.property.2.1.trans (ends.property.2.2.1.trans hmem.1)),
          hmem.2.trans ends.property.2.2.2.2⟩)

omit [Nonempty G] in
theorem physicalClip_pos_iff (x : Source G N) (ends : PhysicalEndpoints) (label : G)
    (column : Fin N) (slot : Fin 2) :
    physicalSlotPoint ends slot (templateCut x column.val) <
        physicalSlotPoint ends slot (labelRight x column label) ↔
      x.val column label ≠ 0 ∧
        if slot = 0 then ends.val.1 < ends.val.2.1 ∧
          PositiveClip (templateCut x column.val) (templateCut x (column.val + 1)) 0 1
        else ends.val.2.2.1 < ends.val.2.2.2 ∧
          PositiveClip (templateCut x column.val) (templateCut x (column.val + 1)) 2 3 := by
  by_cases hz : x.val column label = 0
  · rw [labelRight_eq_left x column label hz]
    simp [hz]
  rw [labelRight_eq_next x column label hz]
  simp only [hz, ne_eq, not_false_eq_true, true_and]
  by_cases hs : slot = 0
  · simpa only [physicalSlotPoint, hs, ite_true, zero_add] using
      (transportPoint_lt_iff (start := 0) (left := templateCut x column.val)
        (right := templateCut x (column.val + 1)) ends.property.2.1)
  · simpa only [physicalSlotPoint, hs, ite_false, show (2 : ℝ) + 1 = 3 by norm_num] using
      (transportPoint_lt_iff (start := 2) (left := templateCut x column.val)
        (right := templateCut x (column.val + 1)) ends.property.2.2.2.1)

def positivePhysicalClips (x : Source G N) (ends : PhysicalEndpoints) (label : G) :
    Finset (Fin N × Fin 2) :=
  Finset.univ.filter fun idx => physicalSlotPoint ends idx.2 (templateCut x idx.1.val) <
    physicalSlotPoint ends idx.2 (labelRight x idx.1 label)

theorem card_positivePhysicalClips_le (x : Source G N) (ends : PhysicalEndpoints) (label : G) :
    (positivePhysicalClips x ends label).card ≤
      ∑ col with columnOwner x col = label,
        clipCount (templateCut x col.val) (templateCut x (col.val + 1)) := by
  let pos (col : Fin N) (slot : Fin 2) : Prop :=
    physicalSlotPoint ends slot (templateCut x col.val) <
      physicalSlotPoint ends slot (labelRight x col label)
  have isOwner {col slot} (h : pos col slot) : columnOwner x col = label := by
    by_contra hne
    exact ((physicalClip_pos_iff x ends label col slot).mp h).1
      (coordinate_eq_zero_of_ne_owner x col label (Ne.symm hne))
  have hitLeft {col} (h : pos col 0) :
      PositiveClip (templateCut x col.val) (templateCut x (col.val + 1)) 0 1 :=
    ((physicalClip_pos_iff x ends label col 0).mp h).2.2
  have hitRight {col} (h : pos col 1) :
      PositiveClip (templateCut x col.val) (templateCut x (col.val + 1)) 2 3 :=
    ((physicalClip_pos_iff x ends label col 1).mp h).2.2
  have count : (∑ index : Fin N × Fin 2, if pos index.1 index.2 then (1 : ℕ) else 0) =
      (positivePhysicalClips x ends label).card := Finset.sum_boole _ _
  rw [← count, Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro col _
  rw [Fin.sum_univ_two]
  by_cases ho : columnOwner x col = label
  · rw [ite_eq_left ho, clipCount]
    apply Nat.add_le_add
    · by_cases h : pos col 0
      · simp [h, hitLeft h]
      · simp [h]
    · by_cases h : pos col 1
      · simp [h, hitRight h]
      · simp [h]
  · have hzero : ¬ pos col 0 := fun h => ho (isOwner h)
    have hone : ¬ pos col 1 := fun h => ho (isOwner h)
    simp [ho, hzero, hone]

private theorem exists_endpoints_ae_of_card_le_two {Index : Type*} [Fintype Index]
  (lo hi : Index → ℝ)
  (bounded : ∀ index, 0 ≤ lo index ∧ lo index ≤ hi index ∧ hi index ≤ 1)
    (separated : Pairwise fun first second => hi first ≤ lo second ∨ hi second ≤ lo first)
    (few : (Finset.univ.filter fun index => lo index < hi index).card ≤ 2) :
    ∃ rep : PhysicalEndpoints,
      (⋃ index, Icc (lo index) (hi index)) =ᵐ[volume] endpointSet rep.val := by
  let active := Finset.univ.filter fun index => lo index < hi index
  have nullIcc {left right : ℝ} (h : right ≤ left) :
      ∀ᵐ point ∂(volume : Measure ℝ), point ∉ Icc left right := by
    apply ae_iff.mpr
    simp only [not_not]
    change volume (Icc left right) = 0
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr h
  have excess : ∀ᵐ point ∂(volume : Measure ℝ), ∀ index,
      ¬ lo index < hi index → point ∉ Icc (lo index) (hi index) := by
    apply ae_all_iff.mpr
    intro index
    by_cases h : lo index < hi index
    · simp [h]
    · simpa [h] using nullIcc (le_of_not_gt h)
  have drop : (⋃ index, Icc (lo index) (hi index)) =ᵐ[volume]
      (⋃ index ∈ active, Icc (lo index) (hi index)) := by
    filter_upwards [excess] with point hpoint
    change (point ∈ ⋃ index, Icc (lo index) (hi index)) =
      (point ∈ ⋃ index ∈ active, Icc (lo index) (hi index))
    simp only [mem_iUnion, exists_prop, active, Finset.mem_filter, Finset.mem_univ, true_and]
    exact propext ⟨
      fun ⟨index, hm⟩ => ⟨index, not_not.mp (fun hn => hpoint index hn hm), hm⟩,
      fun ⟨index, _, hm⟩ => ⟨index, hm⟩⟩
  suffices ∃ rep : PhysicalEndpoints,
      (⋃ index ∈ active, Icc (lo index) (hi index)) =ᵐ[volume] endpointSet rep.val by
    obtain ⟨rep, hrep⟩ := this
    exact ⟨rep, drop.trans hrep⟩
  have hc : active.card = 0 ∨ active.card = 1 ∨ active.card = 2 := by
    change active.card ≤ 2 at few
    omega
  rcases hc with hz | ho | ht
  · rw [Finset.card_eq_zero.mp hz]
    refine ⟨⟨(0, 0, 0, 0), by norm_num⟩, ?_⟩
    filter_upwards [nullIcc (le_rfl : (0 : ℝ) ≤ 0)] with point hp
    have hn : point ≠ 0 := by simpa only [Icc_self, mem_singleton_iff] using hp
    change (point ∈ ⋃ index ∈ (∅ : Finset Index), Icc (lo index) (hi index)) =
      (point ∈ Icc (0 : ℝ) 0 ∪ Icc 0 0)
    simp [hn]
  · obtain ⟨index, heq⟩ := Finset.card_eq_one.mp ho
    rw [heq]
    obtain ⟨ha, hb, hc⟩ := bounded index
    refine ⟨⟨(0, 0, lo index, hi index), le_rfl, le_rfl, ha, hb, hc⟩, ?_⟩
    filter_upwards [nullIcc (le_rfl : (0 : ℝ) ≤ 0)] with point hp
    have hn : point ≠ 0 := by simpa only [Icc_self, mem_singleton_iff] using hp
    change (point ∈ ⋃ other ∈ ({index} : Finset Index), Icc (lo other) (hi other)) =
      (point ∈ Icc (0 : ℝ) 0 ∪ Icc (lo index) (hi index))
    simp [hn]
  · obtain ⟨first, second, hne, heq⟩ := Finset.card_eq_two.mp ht
    rw [heq]
    obtain ⟨ha, hb, hc⟩ := bounded first
    obtain ⟨hd, he, hf⟩ := bounded second
    have unionEq : (⋃ index ∈ ({first, second} : Finset Index), Icc (lo index) (hi index)) =
        Icc (lo first) (hi first) ∪ Icc (lo second) (hi second) := by
      ext point
      simp only [mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton, mem_union]
      constructor
      · rintro ⟨index, rfl | rfl, h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨first, Or.inl rfl, h⟩
        · exact ⟨second, Or.inr rfl, h⟩
    rw [unionEq]
    rcases separated hne with h | h
    · exact ⟨⟨(lo first, hi first, lo second, hi second), ha, hb, h, he, hf⟩,
        Filter.EventuallyEq.rfl⟩
    · exact ⟨⟨(lo second, hi second, lo first, hi first), hd, he, h, hb, hc⟩,
        Filter.EventuallyEq.of_eq (union_comm ..)⟩

omit [Nonempty G] in
theorem physicalCakeSet_ae_twoIntervals (x : Source G N) (ends : PhysicalEndpoints) (label : G)
    (few : (positivePhysicalClips x ends label).card ≤ 2) :
    ∃ rep : PhysicalEndpoints,
      (physicalCakeSet x ends label).val =ᵐ[volume] endpointSet rep.val := by
  let lo (idx : Fin N × Fin 2) := physicalSlotPoint ends idx.2 (templateCut x idx.1.val)
  let hi (idx : Fin N × Fin 2) := physicalSlotPoint ends idx.2 (labelRight x idx.1 label)
  have unionEq : (physicalCakeSet x ends label).val = ⋃ idx, Icc (lo idx) (hi idx) := by
    rw [physicalCakeSet, selectedCakeSet_val]
    ext point
    simp only [mem_iUnion, Prod.exists]
    apply exists_congr
    intro column
    rw [Fin.exists_fin_two]
    rfl
  rw [unionEq]
  apply exists_endpoints_ae_of_card_le_two lo hi _ _ few
  · intro idx
    exact ⟨(physicalSlotPoint_mem ends idx.2 _).1,
      physicalSlotPoint_mono ends idx.2 (templateCut_le_labelRight x idx.1 label),
      (physicalSlotPoint_mem ends idx.2 _).2⟩
  · have within {first second : Fin N} (h : first < second) (slot : Fin 2) :
        hi (first, slot) ≤ lo (second, slot) :=
      physicalSlotPoint_mono ends slot ((labelRight_le_next x first label).trans
        (templateCut_mono x (show first.val + 1 ≤ second.val from h)))
    have across (source target : ℝ) :
        physicalSlotPoint ends 0 source ≤ physicalSlotPoint ends 1 target :=
      (transportPoint_mem 0 source ends.property.2.1).2.trans
        (ends.property.2.2.1.trans (transportPoint_mem 2 target ends.property.2.2.2.1).1)
    rintro ⟨first, firstSlot⟩ ⟨second, secondSlot⟩ hne
    by_cases hs : firstSlot = secondSlot
    · subst secondSlot
      have hcol : first ≠ second := fun h => hne (Prod.ext h rfl)
      rcases lt_or_gt_of_ne hcol with h | h
      · exact Or.inl (within h firstSlot)
      · exact Or.inr (within h firstSlot)
    · by_cases hfirst : firstSlot = 0
      · have hsecond : secondSlot = 1 := by omega
        exact Or.inl (by simpa only [lo, hi, hfirst, hsecond] using
          (across (labelRight x first label) (templateCut x second.val)))
      · have hsecond : secondSlot = 0 := by omega
        have hfirstOne : firstSlot = 1 := by omega
        exact Or.inr (by simpa only [lo, hi, hfirstOne, hsecond] using
          (across (labelRight x second label) (templateCut x first.val)))

theorem exists_cyclic_card_positivePhysicalClips_le_two {p : ℕ} [NeZero p]
    (x : CyclicSource p) (ends : PhysicalEndpoints) :
    ∃ label, (positivePhysicalClips x ends label).card ≤ 2 := by
  let e : Fin p ≃ Multiplicative (ZMod p) := (ZMod.finEquiv p).toEquiv
  let left := fun column : Fin (3 * p - 2) => templateCut x column.val
  let right := fun column : Fin (3 * p - 2) => templateCut x (column.val + 1)
  have ordered :
      ∀ ⦃first second : Fin (3 * p - 2)⦄, first < second → right first ≤ left second := by
    intro first second h
    exact templateCut_mono x (show first.val + 1 ≤ second.val from h)
  have budget : positiveTemplateCount left right ≤ 3 * p - 2 := by
    unfold positiveTemplateCount
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (fun col => left col < right col) Finset.univ)
  obtain ⟨agent, hagent⟩ := exists_label_clipCount_le_two
    (fun column => e.symm (columnOwner x column)) (Nat.pos_of_ne_zero (NeZero.ne p)) ordered budget
  refine ⟨e agent, (card_positivePhysicalClips_le x ends (e agent)).trans (le_trans ?_ hagent)⟩
  apply le_of_eq
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext column
  simp only [Finset.mem_filter, e.symm_apply_eq]

theorem isCompact_twoIntervalPieces : IsCompact (range piece) := by
  rw [← image_univ]
  apply IsCompact.image _ continuous_piece
  have hc : IsClosed {ends : Endpoints | Ordered ends} := by
    have hfirst : Continuous (fun ends : Endpoints => ends.1) := continuous_fst
    have hsecond : Continuous (fun ends : Endpoints => ends.2.1) :=
      continuous_fst.comp continuous_snd
    have hthird : Continuous (fun ends : Endpoints => ends.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hlast : Continuous (fun ends : Endpoints => ends.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    exact (isClosed_le continuous_const hfirst).inter ((isClosed_le hfirst hsecond).inter
      ((isClosed_le hsecond hthird).inter
        ((isClosed_le hthird hlast).inter (isClosed_le hlast continuous_const))))
  apply (isCompact_iff_isCompact_univ (s := {ends : Endpoints | Ordered ends})).mp
  refine (isCompact_Icc (a := ((0, 0, 0, 0) : Endpoints))
    (b := (1, 1, 1, 1))).of_isClosed_subset hc ?_
  rintro ends ⟨hfirst, hsecond, hthird, hlast, hbound⟩
  exact ⟨⟨hfirst, hfirst.trans hsecond, hfirst.trans (hsecond.trans hthird),
    hfirst.trans (hsecond.trans (hthird.trans hlast))⟩,
    ⟨hsecond.trans (hthird.trans (hlast.trans hbound)), hthird.trans (hlast.trans hbound),
      hlast.trans hbound, hbound⟩⟩

theorem exists_cyclic_physicalPiece_mem_twoIntervalPieces {p : ℕ} [NeZero p]
    (x : CyclicSource p) (ends : PhysicalEndpoints) :
    ∃ label, physicalPiece x ends label ∈ range piece := by
  obtain ⟨label, few⟩ := exists_cyclic_card_positivePhysicalClips_le_two x ends
  obtain ⟨rep, hrep⟩ := physicalCakeSet_ae_twoIntervals x ends label few
  refine ⟨label, rep, ?_⟩
  rw [physicalPiece_eq_mk]
  exact (mk_eq_mk_iff _ _).mpr hrep.symm

theorem sum_physicalCakeSet_length (x : Source G N) (ends : PhysicalEndpoints) :
    (∑ label, volume.real (physicalCakeSet x ends label).val) = endpointLength ends.val := by
  have partition := physicalCakeSet_partition x ends
  have finite (label : G) : volume (physicalCakeSet x ends label).val ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (physicalCakeSet x ends label).property.2)
  have hadd := measureReal_biUnion_finset₀ (s := (Finset.univ : Finset G))
    (f := fun label => (physicalCakeSet x ends label).val) (μ := volume)
    (fun _ _ _ _ hne => partition.2 hne)
    (fun label _ => (physicalCakeSet x ends label).property.1.nullMeasurableSet)
    (fun label _ => finite label)
  simp only [Finset.mem_univ, iUnion_true, partition.1, volumeReal_endpointSet] at hadd
  exact hadd.symm

theorem exists_cyclic_physicalPiece_mem_fixedLength {p : ℕ} [NeZero p]
    (x : CyclicSource p) (ends : PhysicalEndpoints) (length : ℝ)
    (parentLength : endpointLength ends.val = (p : ℝ) * length)
    (equalLengths : ∀ first second, volume.real (physicalCakeSet x ends first).val =
      volume.real (physicalCakeSet x ends second).val) :
    ∃ label, physicalPiece x ends label ∈ piece '' fixedLength length := by
  obtain ⟨label, few⟩ := exists_cyclic_card_positivePhysicalClips_le_two x ends
  obtain ⟨rep, hrep⟩ := physicalCakeSet_ae_twoIntervals x ends label few
  have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr
        (show Fin p ≃ Multiplicative (ZMod p) from (ZMod.finEquiv p).toEquiv)).symm
  have hconst : (∑ other, volume.real (physicalCakeSet x ends other).val) =
      (p : ℝ) * volume.real (physicalCakeSet x ends label).val := by
    simp only [equalLengths _ label, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hpositive : (0 : ℝ) < p := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p))
  have measured : volume.real (physicalCakeSet x ends label).val = length :=
    mul_left_cancel₀ hpositive.ne'
      (hconst.symm.trans ((sum_physicalCakeSet_length x ends).trans parentLength))
  refine ⟨label, rep, ?_, ?_⟩
  · change endpointLength rep.val = length
    rw [← volumeReal_endpointSet, ← measureReal_congr hrep, measured]
  · rw [physicalPiece_eq_mk]
    exact (mk_eq_mk_iff _ _).mpr hrep.symm


end

end FairDivision.Cake.IntervalTemplates.JoinPartition
