import FairDivision.Cake.OrderedCutIncidence
import BalancedFairDivision.Addendum.SmallThreeRoundingMasks
import FairDivision.Topology.ConstrainedNecklace.FullLabelFaces
import BalancedFairDivision.Addendum.ItemsThreeSlotColumns
import Batteries.Tactic.OpenPrivate

/-! Reindexing the midpoint's positive slots gives a strictly ordered cut
sequence with the same item incidence as the grid face. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace FairDivision.BF.Addendum.SmallThreeCutRepresentation

open FairDivision.Topology
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Cake.NecklaceItemOverlaps SmallThreeGridModel SmallThreeRoundingWeights
open SmallThreeRoundingMasks FairDivision.Topology.ConstrainedNecklace.FullLabelFaces ItemsThreeSlotColumns FairDivision.Cake.OrderedCutIncidence

open private clip_mono from FairDivision.Cake.NecklaceItemOverlaps

private def cumulative {k : ℕ} (len : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ i, if i.val < j then len i else 0

private theorem cumulative_strict {k : ℕ} (len : Fin k → ℝ) (positive : ∀ i, 0 < len i) :
    StrictMono (fun j : Fin (k+1) => cumulative len j.val) := by
  intro a b ab
  have leftBound : a.val < k := by have h := b.isLt; omega
  let special : Fin k := ⟨a.val,leftBound⟩
  unfold cumulative
  refine Finset.sum_lt_sum ?_ ⟨special,Finset.mem_univ _,?_⟩
  · intro i _
    by_cases before : i.val < a.val
    · have later : i.val < b.val := before.trans ab
      simp only [ite_eq_left before, ite_eq_left later, le_refl]
    · rw [ite_eq_right before]
      split
      · exact (positive i).le
      · exact le_rfl
  · have right : special.val < b.val := ab
    have notLeft : ¬special.val < a.val := Nat.lt_irrefl _
    rw [ite_eq_left right, ite_eq_right notLeft]
    exact positive special

private theorem cumulative_step {k : ℕ} (len : Fin k → ℝ) (j : Fin k) :
    cumulative len (j.val+1) = cumulative len j.val + len j := by
  classical
  unfold cumulative
  calc
    _ = ∑ i : Fin k, ((if i.val < j.val then len i else 0) + if i = j then len i else 0) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases lt_trichotomy i.val j.val with before | same | after
      · have earlier : i.val < j.val + 1 := by omega
        have ne : i ≠ j := fun eq => (ne_of_lt before) (congrArg Fin.val eq)
        simp [before, earlier, ne]
      · have eq : i = j := Fin.ext same
        subst i
        simp
      · have notBefore : ¬ i.val < j.val := by omega
        have notEarlier : ¬ i.val < j.val + 1 := by omega
        have ne : i ≠ j := fun eq => (ne_of_gt after) (congrArg Fin.val eq)
        simp [notBefore, notEarlier, ne]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem sum_active {n : ℕ} (F : AllowedFace n) (fn : Vertex n → ℝ)
    (outside : ∀ a ∉ F.val, fn a = 0) :
    (∑ i, fn (activeVertex F i).val) = ∑ a, fn a := by
  calc
    _ = ∑ a : ↥F.val, fn a.val := (activeVertex F).sum_comp _
    _ = ∑ a ∈ F.val, fn a := (Finset.sum_subtype F.val (by simp) fn).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => outside a ha)

private theorem positive_clip_difference {t l r : ℝ} (ordered : l < r) :
    0 < clip t r - clip t l ↔ l < t+1 ∧ t < r := by
  rw [sub_pos]
  unfold clip
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · by_contra! opposite
      have hmax : (1 : ℝ) ≤ max 0 (l-t) :=
        (show (1 : ℝ) ≤ l-t by linarith).trans (le_max_right _ _)
      rw [min_eq_left hmax] at h
      exact h.not_ge (min_le_left _ _)
    · by_contra! opposite
      rw [max_eq_left (sub_nonpos.mpr opposite), min_eq_right zero_le_one] at h
      exact h.not_ge (le_min zero_le_one (le_max_left _ _))
  · rintro ⟨below,above⟩
    have peak : max (0 : ℝ) (l-t) < 1 := max_lt zero_lt_one (by linarith)
    have compare : max (0 : ℝ) (l-t) < max 0 (r-t) :=
      max_lt ((sub_pos.mpr above).trans_le (le_max_right _ _))
        ((sub_lt_sub_right ordered t).trans_le (le_max_right _ _))
    exact (min_le_right (1 : ℝ) _).trans_lt (lt_min peak compare)

set_option maxHeartbeats 1600000 in
theorem face_cut_representation_full {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    ∃ (k : ℕ) (cuts : OrderedCuts m k) (label : Fin k → Fin 3), 3 ≤ k ∧ k ≤ 5 ∧
      Function.Surjective label ∧
      (∀ s, (Finset.univ.filter fun i => label i = s).card ≤ 2) ∧
      ∀ g, allowedAt hm F g = Supports cuts label g := by
  classical
  let w := facePoint hm F
  let support := supportFace (by decide : 0 < 3) ⟨w,facePoint_mem_slice hm F⟩
  let k := (activeSlots support).card
  let label := columnLabel support
  let len (i : Fin k) := (m : ℝ) * w.val (activeVertex support i).val
  have mPos : (0 : ℝ) < m := by exact_mod_cast hm
  have positive (i : Fin k) : 0 < len i :=
    mul_pos mPos ((mem_finiteSimplexSupport_iff w _).mp (activeVertex support i).property)
  have inactive (a : Vertex 3) (ha : a ∉ support.val) : w.val a = 0 :=
    le_antisymm (le_of_not_gt (fun z => ha ((mem_finiteSimplexSupport_iff w _).mpr z))) (w.2.1 a)
  have finish : cumulative len k = m := by
    have mass : (∑ i : Fin k, w.val (activeVertex support i).val) = 1 :=
      (sum_active support w.val inactive).trans w.2.2
    simp only [cumulative, Fin.isLt, ite_true, len, ← Finset.mul_sum, mass, mul_one]
  let cuts : OrderedCuts m k := ⟨fun j => cumulative len j.val, cumulative_strict len positive,
    by simp [cumulative], finish⟩
  have cutLeft (i : Fin k) : cuts.coord i.castSucc =
      slotPrefix m w (activeVertex support i).val.2.val := by
    let stop := (activeVertex support i).val.2.val
    let f (a : Vertex 3) := if a.2.val < stop then w.val a else 0
    have reindexed : (∑ j : Fin k, f (activeVertex support j).val) = ∑ a : Vertex 3, f a :=
      sum_active support f (fun a ha => by simp [f, inactive a ha])
    have bySlot :
        (∑ a : Vertex 3, f a) =
          ∑ c : Slot 3, if c.val < stop then ∑ s, w.val (s,c) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases before : c.val < stop <;> simp [f, before]
    change cumulative len i.val = slotPrefix m w stop
    unfold cumulative slotPrefix
    rw [← bySlot, ← reindexed, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have eq : j.val < i.val ↔ (activeVertex support j).val.2.val < stop :=
      activeVertex_lt_iff support j i
    by_cases before : j.val < i.val
    · simp only [ite_eq_left before, len, f, ite_eq_left (eq.mp before)]
    · simp only [ite_eq_right before, f, ite_eq_right (mt eq.mpr before), mul_zero]
  have cutRight (i : Fin k) : cuts.coord i.succ =
      slotPrefix m w (activeVertex support i).val.2.val + len i := by
    change cumulative len (i.val+1) = _
    rw [cumulative_step, ← cutLeft i]
    rfl
  have count : k = support.val.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr (activeVertex support)
  have bounds : 3 ≤ k ∧ k ≤ 5 := by simpa [count] using face_card_bounds support
  have covers : Function.Surjective label := by
    intro s
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ((columnLabel_count support s).1)
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  refine ⟨k,cuts,label,bounds.1,bounds.2,covers,fun s => (columnLabel_count support s).2,?_⟩
  intro g
  ext s
  rw [mem_allowedAt_iff_pos, Supports, Finset.mem_image]
  let gain (c : Slot 3) := clip g.val (slotPrefix m w c.val + (m : ℝ) * w.val (s,c)) -
    clip g.val (slotPrefix m w c.val)
  have nonnegative (c : Slot 3) : 0 ≤ gain c := sub_nonneg.mpr (clip_mono g.val
    (le_add_of_nonneg_right (mul_nonneg mPos.le (w.2.1 (s,c)))))
  change (0 < ∑ c, gain c) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun c _ => nonnegative c)]
  constructor
  · rintro ⟨c,_,gainPos⟩
    have slotPos : 0 < w.val (s,c) := by
      by_contra! zero
      have noMass := le_antisymm zero (w.2.1 (s,c))
      simp [gain,noMass] at gainPos
    have inSupport : (s,c) ∈ support.val := (mem_finiteSimplexSupport_iff w _).mpr slotPos
    obtain ⟨i,ei⟩ := (activeVertex support).surjective ⟨(s,c),inSupport⟩
    have valEq : (activeVertex support i).val = (s,c) := congrArg Subtype.val ei
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,congrArg Prod.fst valEq⟩
    unfold Hits
    rw [cutLeft, cutRight]
    simp only [len, valEq]
    exact (positive_clip_difference (lt_add_of_pos_right _ (mul_pos mPos slotPos))).mp gainPos
  · rintro ⟨i,hi,ei⟩
    let c := (activeVertex support i).val.2
    have valEq : (activeVertex support i).val = (s,c) := Prod.ext ei rfl
    have hit := (Finset.mem_filter.mp hi).2
    unfold Hits at hit
    rw [cutLeft, cutRight] at hit
    simp only [len, valEq] at hit
    exact ⟨c,Finset.mem_univ _,(positive_clip_difference
      (lt_add_of_pos_right _ (show 0 < (m : ℝ) * w.val (s,c) by
        simpa only [len, valEq] using positive i))).mpr hit⟩

theorem face_cut_representation {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    ∃ (k : ℕ) (cuts : OrderedCuts m k) (label : Fin k → Fin 3), 3 ≤ k ∧ k ≤ 5 ∧
      Function.Surjective label ∧ ∀ g, allowedAt hm F g = Supports cuts label g := by
  obtain ⟨k,cuts,label,low,high,covers,_,incidence⟩ := face_cut_representation_full hm F
  exact ⟨k,cuts,label,low,high,covers,incidence⟩


end FairDivision.BF.Addendum.SmallThreeCutRepresentation
