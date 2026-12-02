import BalancedFairDivision.Addendum.CakeQueryUpper
import BalancedFairDivision.Addendum.CakeQueryLowerHeadlineStatement
import Mathlib.Order.Interval.Set.Union

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeRWUpperDivision

open Set MeasureTheory CakeQueryModel CakeQueryUpper CakeQueryLowerHeadline
open scoped BigOperators

def slotSet {slots : ℕ} (cuts : Fin (slots + 1) → Point) (slot : Fin slots) : Set ℝ :=
  Icc (cuts (leftCut slot) : ℝ) (cuts (rightCut slot) : ℝ)

def division {n slots : ℕ} (label : Fin slots → Fin n)
    (cuts : Fin (slots + 1) → Point) : Division n :=
  fun agent => ⋃ slot ∈ owned label agent, slotSet cuts slot

theorem leftCut_le_rightCut {slots : ℕ} (slot : Fin slots) : leftCut slot ≤ rightCut slot :=
  Fin.le_iff_val_le_val.mpr (Nat.le_succ slot.val)

private theorem slotSet_subset_cake {slots : ℕ} (cuts : Fin (slots + 1) → Point)
    (slot : Fin slots) : slotSet cuts slot ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (cuts (leftCut slot)).property.1 (cuts (rightCut slot)).property.2

theorem slotSet_pairwise_aedisjoint {slots : ℕ} {cuts : Fin (slots + 1) → Point}
    (hmono : Monotone cuts) : Pairwise fun i j => AEDisjoint volume (slotSet cuts i) (slotSet cuts j) := by
  have forward {i j : Fin slots} (hij : i < j) :
      AEDisjoint volume (slotSet cuts i) (slotSet cuts j) := by
    have hindex : rightCut i ≤ leftCut j :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_iff_val_lt_val.mp hij))
    have horder : (cuts (rightCut i) : ℝ) ≤ (cuts (leftCut j) : ℝ) := hmono hindex
    have hd : Disjoint (Ioc (cuts (leftCut i) : ℝ) (cuts (rightCut i) : ℝ))
        (Ioc (cuts (leftCut j) : ℝ) (cuts (rightCut j) : ℝ)) := Ioc_disjoint_Ioc_of_le horder
    exact hd.aedisjoint.congr Ioc_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact forward h
  · exact (forward h).symm

private theorem openLeft_cake_subset_union {n slots : ℕ} (label : Fin slots → Fin n)
    (cuts : Fin (slots + 1) → Point) (hstart : (cuts 0 : ℝ) = 0)
    (hfinish : (cuts (Fin.last slots) : ℝ) = 1) :
    Ioc (0 : ℝ) 1 ⊆ ⋃ agent, division label cuts agent := by
  let index (k : ℕ) : Fin (slots + 1) := ⟨min k slots, Nat.lt_succ_of_le (Nat.min_le_right k slots)⟩
  let point (k : ℕ) : ℝ := cuts (index k)
  have hzero : index 0 = 0 := Fin.ext (by change min 0 slots = 0; simp)
  have hlast : index slots = Fin.last slots := Fin.ext (by change min slots slots = slots; simp)
  intro x hx
  have hx' : x ∈ Ioc (point 0) (point slots) := by
    simpa only [point, hzero, hlast, hstart, hfinish] using hx
  have hmem := Ioc_subset_biUnion_Ioc slots point hx'
  simp only [mem_iUnion] at hmem
  obtain ⟨k, hk, hkx⟩ := hmem
  have hlt : k < slots := Finset.mem_range.mp hk
  let slot : Fin slots := ⟨k, hlt⟩
  have hleft : index k = leftCut slot := Fin.ext (Nat.min_eq_left hlt.le)
  have hright : index (k + 1) = rightCut slot := Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt hlt))
  have hslot : x ∈ slotSet cuts slot := by
    apply Ioc_subset_Icc_self
    simpa only [point, hleft, hright] using hkx
  have howned : slot ∈ owned label (label slot) := by simp [owned]
  exact mem_iUnion.mpr ⟨label slot, mem_iUnion.mpr ⟨slot, mem_iUnion.mpr ⟨howned, hslot⟩⟩⟩

theorem division_isComplete {n slots : ℕ} (label : Fin slots → Fin n)
    {cuts : Fin (slots + 1) → Point} (hmono : Monotone cuts)
    (hstart : (cuts 0 : ℝ) = 0) (hfinish : (cuts (Fin.last slots) : ℝ) = 1) :
    IsComplete (division label cuts) := by
  refine ⟨?_, ?_⟩
  · have hcover := openLeft_cake_subset_union label cuts hstart hfinish
    filter_upwards [Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1)] with x hx
    exact propext ⟨fun h => by
      simp only [division, mem_iUnion] at h
      obtain ⟨_, slot, _, hs⟩ := h
      exact slotSet_subset_cake cuts slot hs, fun h => hcover (hx.mpr h)⟩
  · intro i j hij
    unfold division
    rw [AEDisjoint.iUnion_left_iff]
    intro a
    rw [AEDisjoint.iUnion_left_iff]
    intro ha
    rw [AEDisjoint.iUnion_right_iff]
    intro b
    rw [AEDisjoint.iUnion_right_iff]
    intro hb
    apply slotSet_pairwise_aedisjoint hmono
    intro hab
    subst b
    have hai : label a = i := (Finset.mem_filter.mp ha).2
    have haj : label a = j := (Finset.mem_filter.mp hb).2
    exact hij (hai.symm.trans haj)

theorem division_isTwoIntervalUnion {n slots : ℕ} (label : Fin slots → Fin n)
    {cuts : Fin (slots + 1) → Point} (hmono : Monotone cuts) (agent : Fin n)
    (htwo : (owned label agent).card ≤ 2) : IsTwoIntervalUnion (division label cuts agent) := by
  classical
  let ends (slot : Fin slots) : ℝ × ℝ := (cuts (leftCut slot), cuts (rightCut slot))
  refine ⟨(owned label agent).image ends, Finset.card_image_le.trans htwo, ?_, ?_⟩
  · intro ab hab
    obtain ⟨slot, _, rfl⟩ := Finset.mem_image.mp hab
    exact ⟨hmono (leftCut_le_rightCut slot), slotSet_subset_cake cuts slot⟩
  · have heq : division label cuts agent =
        ⋃ ab ∈ (owned label agent).image ends, Icc ab.1 ab.2 := by
      ext x
      simp only [division, mem_iUnion]
      constructor
      · rintro ⟨slot, hslot, hx⟩
        exact ⟨ends slot, Finset.mem_image_of_mem ends hslot, hx⟩
      · rintro ⟨ab, hab, hx⟩
        obtain ⟨slot, hslot, rfl⟩ := Finset.mem_image.mp hab
        exact ⟨slot, hslot, hx⟩
    exact Filter.EventuallyEq.of_eq heq

theorem volumeReal_division {n slots : ℕ} (label : Fin slots → Fin n)
    {cuts : Fin (slots + 1) → Point} (hmono : Monotone cuts) (agent : Fin n) :
    volume.real (division label cuts agent) = shareLength label cuts agent := by
  have hadd := measureReal_biUnion_finset₀ (μ := (volume : Measure ℝ))
    (s := owned label agent) (f := slotSet cuts)
    (fun _ _ _ _ hne => slotSet_pairwise_aedisjoint hmono hne)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet)
    (fun slot _ => by rw [slotSet, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc
    _ = ∑ slot ∈ owned label agent, volume.real (slotSet cuts slot) := hadd
    _ = shareLength label cuts agent := by
      unfold shareLength
      apply Finset.sum_congr rfl
      intro slot _
      have hle : (cuts (leftCut slot) : ℝ) ≤ (cuts (rightCut slot) : ℝ) :=
        hmono (leftCut_le_rightCut slot)
      rw [Measure.real, slotSet, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

end FairDivision.BF.Addendum.CakeRWUpperDivision
