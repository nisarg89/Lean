import BalancedFairDivision.Addendum.CakeFavoriteSource
import BalancedFairDivision.Addendum.CakeRoundingGeometry
import BalancedFairDivision.Addendum.HeterogeneousTwoRounding
import BalancedFairDivision.Addendum.AdmissibleScoreIntervals

/-! Actual item overlaps on the balanced cake source. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.HeterogeneousTwoExistence

open scoped BigOperators
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open FairDivision.Topology

noncomputable def slotPrefix {n : ℕ} (m : ℕ) (weight : Weights n) (stop : ℕ) : ℝ :=
  (m : ℝ) * ∑ slot : Slot n, if slot.val < stop then ∑ label, weight.val (label, slot) else 0

noncomputable def clip (item point : ℝ) : ℝ := min 1 (max 0 (point - item))

noncomputable def overlap {n m : ℕ} (weight : Weights n) (label : Fin n) (item : Fin m) : ℝ :=
  ∑ slot : Slot n,
    (clip item.val (slotPrefix m weight slot.val + (m : ℝ) * weight.val (label, slot)) -
      clip item.val (slotPrefix m weight slot.val))

private theorem clip_mono (item : ℝ) : Monotone (clip item) := by
  intro left right h
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

theorem overlap_nonneg {n m : ℕ} (weight : Weights n) (label : Fin n) (item : Fin m) :
    0 ≤ overlap weight label item := by
  exact Finset.sum_nonneg fun slot _ => sub_nonneg.mpr <| clip_mono _ <|
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (weight.property.1 _))

theorem continuous_overlap {n m : ℕ} (label : Fin n) (item : Fin m) :
    Continuous (fun weight : Weights n => overlap weight label item) := by
  have hPrefix (stop : ℕ) : Continuous (fun weight : Weights n => slotPrefix m weight stop) := by
    apply continuous_const.mul
    apply continuous_finsetSum _
    intro slot _
    split_ifs
    · exact continuous_finsetSum _ fun label _ =>
        (continuous_apply (label, slot)).comp continuous_subtype_val
    · exact continuous_const
  have clipped : Continuous (clip item.val) :=
    continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))
  exact continuous_finsetSum _ fun slot _ =>
    (clipped.comp ((hPrefix _).add (continuous_const.mul
      ((continuous_apply (label, slot)).comp continuous_subtype_val)))).sub
      (clipped.comp (hPrefix _))

private theorem sum_fin_differences (count : ℕ) (value : ℕ → ℝ) :
    (∑ index : Fin count, (value (index.val + 1) - value index.val)) =
      value count - value 0 := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ index : Fin count, (value (index.val + 1) - value index.val)) +
      (value (count + 1) - value count) = _
    rw [ih]
    ring

private theorem slotPrefix_zero {n : ℕ} (m : ℕ) (weight : Weights n) :
    slotPrefix m weight 0 = 0 := by simp [slotPrefix]

private theorem slotPrefix_last {n : ℕ} (m : ℕ) (weight : Weights n) :
    slotPrefix m weight (3 * n - 2) = m := by
  have total : (∑ slot : Slot n, ∑ label : Fin n, weight.val (label, slot)) = 1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact weight.property.2
  simp only [slotPrefix, Fin.isLt, ite_true, total, mul_one]

private theorem slotPrefix_succ {n : ℕ} (m : ℕ) (weight : Weights n) (slot : Slot n) :
    slotPrefix m weight (slot.val + 1) =
      slotPrefix m weight slot.val + (m : ℝ) * ∑ label, weight.val (label, slot) := by
  unfold slotPrefix
  rw [← mul_add]
  congr 1
  have step (other : Slot n) :
      (if other.val < slot.val + 1 then ∑ label, weight.val (label, other) else 0) =
      (if other.val < slot.val then ∑ label, weight.val (label, other) else 0) +
        (if other = slot then ∑ label, weight.val (label, slot) else 0) := by
    by_cases eq : other = slot
    · subst other
      simp
    · have hne : other.val ≠ slot.val := fun h => eq (Fin.ext h)
      have same : other.val < slot.val + 1 ↔ other.val < slot.val := by omega
      simp [eq, same]
  simp_rw [step, Finset.sum_add_distrib]
  simp

private theorem slotPrefix_mono {n : ℕ} (m : ℕ) (weight : Weights n) :
    Monotone (slotPrefix m weight) := by
  intro left right h
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  exact Finset.sum_le_sum fun slot _ => by
    by_cases hSlot : slot.val < left
    · simp [hSlot, hSlot.trans_le h]
    · simp only [hSlot, ite_false]
      split_ifs
      · exact Finset.sum_nonneg fun label _ => weight.property.1 (label, slot)
      · exact le_rfl

private theorem slot_right_le_next {n : ℕ} (m : ℕ) (weight : Weights n)
    (label : Fin n) (slot : Slot n) :
    slotPrefix m weight slot.val + (m : ℝ) * weight.val (label, slot) ≤
      slotPrefix m weight (slot.val + 1) := by
  rw [slotPrefix_succ]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun other _ => weight.property.1 (other, slot))
      (Finset.mem_univ label)) (Nat.cast_nonneg m)) _

private theorem sum_clip {m : ℕ} {point : ℝ} (hlo : 0 ≤ point) (hhi : point ≤ m) :
    (∑ item : Fin m, clip item.val point) = point := by
  have step (index : ℕ) : clip index point =
      max 0 (point - index) - max 0 (point - (↑(index + 1) : ℝ)) := by
    unfold clip
    push_cast
    by_cases low : point ≤ index
    · simp only [max_eq_left (sub_nonpos.mpr low),
        max_eq_left (show point - ((index : ℝ) + 1) ≤ 0 by linarith),
        min_eq_right zero_le_one, sub_zero]
    · have hpos := sub_nonneg.mpr (le_of_lt (lt_of_not_ge low))
      by_cases high : (index : ℝ) + 1 ≤ point
      · simp only [max_eq_right hpos, min_eq_left (show 1 ≤ point - index by linarith),
          max_eq_right (sub_nonneg.mpr high)]
        ring
      · have below := le_of_lt (lt_of_not_ge high)
        simp only [max_eq_right hpos, min_eq_right (show point - index ≤ 1 by linarith),
          max_eq_left (sub_nonpos.mpr below), sub_zero]
  let value (index : ℕ) := max 0 (point - (index : ℝ))
  calc
    _ = -(∑ index : Fin m, (value (index.val + 1) - value index.val)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro index _
      exact (step index.val).trans (neg_sub _ _).symm
    _ = point := by
      rw [sum_fin_differences]
      simp [value, max_eq_left (sub_nonpos.mpr hhi), max_eq_right hlo]

theorem sum_overlap_row {n m : ℕ} (weight : Weights n) (label : Fin n) :
    ∑ item : Fin m, overlap weight label item = (m : ℝ) * labelMass weight label := by
  unfold overlap labelMass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro slot _
  have hlo : 0 ≤ slotPrefix m weight slot.val :=
    (slotPrefix_zero m weight).symm.trans_le (slotPrefix_mono m weight (Nat.zero_le _))
  have hright := le_add_of_nonneg_right (a := slotPrefix m weight slot.val)
    (mul_nonneg (Nat.cast_nonneg m) (weight.property.1 (label, slot)))
  have hhi := (slot_right_le_next m weight label slot).trans
    ((slotPrefix_mono m weight (Nat.succ_le_of_lt slot.isLt)).trans_eq (slotPrefix_last m weight))
  rw [Finset.sum_sub_distrib, sum_clip (hlo.trans hright) hhi, sum_clip hlo (hright.trans hhi)]
  ring

theorem sum_overlap_column {n m : ℕ} {weight : Weights n} (hSource : weight ∈ source n)
    (item : Fin m) : ∑ label, overlap weight label item = 1 := by
  classical
  unfold overlap
  rw [Finset.sum_comm]
  have step (slot : Slot n) :
      (∑ label, (clip item.val (slotPrefix m weight slot.val + (m : ℝ) * weight.val (label, slot)) -
        clip item.val (slotPrefix m weight slot.val))) =
      clip item.val (slotPrefix m weight (slot.val + 1)) -
        clip item.val (slotPrefix m weight slot.val) := by
    by_cases hex : ∃ label, 0 < weight.val (label, slot)
    · obtain ⟨label, hlabel⟩ := hex
      have zero (other : Fin n) (hne : other ≠ label) : weight.val (other, slot) = 0 := by
        refine le_antisymm (le_of_not_gt fun hpos => ?_) (weight.property.1 _)
        have same : (other, slot) = (label, slot) := hSource.1 _
          ((mem_finiteSimplexSupport_iff weight (other, slot)).mpr hpos)
          _ ((mem_finiteSimplexSupport_iff weight (label, slot)).mpr hlabel) rfl
        exact hne (congrArg Prod.fst same)
      have hTotal : ∑ other, weight.val (other, slot) = weight.val (label, slot) := by
        apply Finset.sum_eq_single label
        · exact fun other _ hne => zero other hne
        · simp
      rw [slotPrefix_succ, hTotal, Finset.sum_eq_single label]
      · intro other _ hne
        simp [zero other hne]
      · simp
    · have zero (label : Fin n) : weight.val (label, slot) = 0 :=
        le_antisymm (le_of_not_gt fun hpos => hex ⟨label, hpos⟩) (weight.property.1 _)
      simp [slotPrefix_succ, zero]
  simp_rw [step]
  rw [sum_fin_differences (3 * n - 2) (fun stop => clip item.val (slotPrefix m weight stop)),
    slotPrefix_zero, slotPrefix_last]
  have bound : (item.val : ℝ) + 1 ≤ m := by exact_mod_cast item.isLt
  unfold clip
  rw [max_eq_right (by linarith), min_eq_left (by linarith),
    max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg item.val))]
  norm_num

end FairDivision.BF.Addendum.HeterogeneousTwoExistence
