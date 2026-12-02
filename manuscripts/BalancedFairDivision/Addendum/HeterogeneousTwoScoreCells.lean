import BalancedFairDivision.Addendum.HeterogeneousTwoExistence
import BalancedFairDivision.Addendum.CakeSimplexScoreSelection

/-! Closed integer bins for the actual item overlaps. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.HeterogeneousTwoScoreCells

open HeterogeneousTwoExistence
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open scoped BigOperators

noncomputable def binClip (item bin : ℕ) (point : ℝ) : ℝ :=
  if bin < item then 0 else if item < bin then 1 else point - item

theorem clip_eq_binClip {item bin : ℕ} {point : ℝ}
    (hpoint : point ∈ Set.Icc (bin : ℝ) ((bin : ℝ) + 1)) :
    clip item point = binClip item bin point := by
  rcases hpoint with ⟨hlower, hupper⟩
  rcases lt_trichotomy bin item with hbefore | heq | hafter
  · have hbound : (bin : ℝ) + 1 ≤ item := by exact_mod_cast hbefore
    simp [clip, binClip, hbefore, max_eq_left (sub_nonpos.mpr (hupper.trans hbound))]
  · subst item
    have hnonneg : 0 ≤ point - bin := sub_nonneg.mpr hlower
    have hone : point - bin ≤ 1 := by linarith
    simp [clip, binClip, max_eq_right hnonneg, min_eq_right hone]
  · have hbound : (item : ℝ) + 1 ≤ bin := by exact_mod_cast hafter
    have hone : 1 ≤ point - item := by linarith
    have hnonneg : 0 ≤ point - item := by linarith
    simp [clip, binClip, hafter, not_lt_of_ge hafter.le, max_eq_right hnonneg, min_eq_left hone]

noncomputable def endpoint {n : ℕ} (m : ℕ) (weight : Weights n) (label : Fin n)
    (slot : Slot n) (right : Bool) : ℝ :=
  slotPrefix m weight slot.val + if right then (m : ℝ) * weight.val (label, slot) else 0

abbrev BinAssignment (n m : ℕ) := Slot n → Bool → Fin (m + 1)

def InBins {n m : ℕ} (bins : BinAssignment n m) (label : Fin n) (weight : Weights n) : Prop :=
  ∀ slot right, endpoint m weight label slot right ∈
    Set.Icc ((bins slot right).val : ℝ) (((bins slot right).val : ℝ) + 1)

theorem overlap_eq_sum_binClip {n m : ℕ} {bins : BinAssignment n m} {label : Fin n}
    {weight : Weights n} (hweight : InBins bins label weight) (item : Fin m) :
    overlap weight label item = ∑ slot : Slot n,
      (binClip item.val (bins slot true).val (endpoint m weight label slot true) -
        binClip item.val (bins slot false).val (endpoint m weight label slot false)) := by
  unfold overlap
  apply Finset.sum_congr rfl
  intro slot _
  rw [← clip_eq_binClip (hweight slot true), ← clip_eq_binClip (hweight slot false)]
  simp [endpoint]

abbrev ScoreCellPoint (n : ℕ) := Slot n → Bool → ℝ

def InScoreCell {n m : ℕ} (bins : BinAssignment n m) (points : ScoreCellPoint n) : Prop :=
  ∀ slot right, points slot right ∈
    Set.Icc ((bins slot right).val : ℝ) (((bins slot right).val : ℝ) + 1)

noncomputable def scoreCellOverlap {n m : ℕ} (bins : BinAssignment n m)
    (item : Fin m) (points : ScoreCellPoint n) : ℝ :=
  ∑ slot : Slot n,
    (binClip item.val (bins slot true).val (points slot true) -
      binClip item.val (bins slot false).val (points slot false))

theorem inScoreCell_segment {n m : ℕ} {bins : BinAssignment n m}
    {left right : ScoreCellPoint n} {t : ℝ}
    (hleft : InScoreCell bins left) (hright : InScoreCell bins right)
    (ht : t ∈ Set.Icc 0 1) :
    InScoreCell bins (fun slot side => (1 - t) * left slot side + t * right slot side) := by
  intro slot side
  rcases hleft slot side with ⟨hleftLower, hleftUpper⟩
  rcases hright slot side with ⟨hrightLower, hrightUpper⟩
  rcases ht with ⟨htLower, htUpper⟩
  have hleftCoeff : 0 ≤ 1 - t := by linarith
  constructor
  · calc
      (bins slot side).val = (1 - t) * (bins slot side).val + t * (bins slot side).val := by ring
      _ ≤ (1 - t) * left slot side + t * right slot side :=
        add_le_add (mul_le_mul_of_nonneg_left hleftLower hleftCoeff)
          (mul_le_mul_of_nonneg_left hrightLower htLower)
  · calc
      (1 - t) * left slot side + t * right slot side ≤
          (1 - t) * ((bins slot side).val + 1) + t * ((bins slot side).val + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hleftUpper hleftCoeff)
          (mul_le_mul_of_nonneg_left hrightUpper htLower)
      _ = (bins slot side).val + 1 := by ring

theorem binClip_affine (item bin : ℕ) (left right t : ℝ) :
    binClip item bin ((1 - t) * left + t * right) =
      (1 - t) * binClip item bin left + t * binClip item bin right := by
  by_cases hbefore : bin < item
  · simp [binClip, hbefore]
  · by_cases hafter : item < bin
    · simp [binClip, hbefore, hafter]
    · have heq : item = bin := by omega
      subst item
      simp [binClip]
      ring

theorem scoreCellOverlap_affine {n m : ℕ} (bins : BinAssignment n m) (item : Fin m)
    (left right : ScoreCellPoint n) (t : ℝ)
    (hleft : InScoreCell bins left) (hright : InScoreCell bins right)
    (ht : t ∈ Set.Icc 0 1) :
    scoreCellOverlap bins item (fun slot side => (1 - t) * left slot side + t * right slot side) =
      (1 - t) * scoreCellOverlap bins item left + t * scoreCellOverlap bins item right := by
  have _hsegment := inScoreCell_segment hleft hright ht
  unfold scoreCellOverlap
  calc
    _ = ∑ slot, ((1 - t) *
          (binClip item.val (bins slot true).val (left slot true) -
            binClip item.val (bins slot false).val (left slot false)) +
        t * (binClip item.val (bins slot true).val (right slot true) -
          binClip item.val (bins slot false).val (right slot false))) := by
      apply Finset.sum_congr rfl
      intro slot _
      rw [binClip_affine, binClip_affine]
      ring
    _ = (1 - t) * (∑ slot,
          (binClip item.val (bins slot true).val (left slot true) -
            binClip item.val (bins slot false).val (left slot false))) +
        t * (∑ slot,
          (binClip item.val (bins slot true).val (right slot true) -
            binClip item.val (bins slot false).val (right slot false))) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by ring

theorem binClip_barycentric {m : ℕ} {V : Type*} [Fintype V]
    (item : Fin m) (bin : ℕ) (x : Convexity.StdSimplex ℝ V) (values : V → ℝ) :
    binClip item.val bin (∑ vertex, x.weights vertex * values vertex) =
      ∑ vertex, x.weights vertex * binClip item.val bin (values vertex) := by
  by_cases hbefore : bin < item.val
  · simp [binClip, hbefore]
  · by_cases hafter : item.val < bin
    · simp [binClip, hbefore, hafter, x.total_of_fintype]
    · have heq : item.val = bin := by omega
      subst bin
      simp only [binClip, lt_self_iff_false, ite_false]
      calc
        (∑ vertex, x.weights vertex * values vertex) - (item.val : ℝ) =
            (∑ vertex, x.weights vertex * values vertex) -
              (∑ vertex, x.weights vertex) * item.val := by
          rw [x.total_of_fintype, one_mul]
        _ = (∑ vertex, x.weights vertex * values vertex) -
              ∑ vertex, x.weights vertex * item.val := by
          rw [← Finset.sum_mul]
        _ = ∑ vertex, (x.weights vertex * values vertex - x.weights vertex * item.val) := by
          rw [← Finset.sum_sub_distrib]
        _ = ∑ vertex, x.weights vertex * (values vertex - item.val) := by
          apply Finset.sum_congr rfl
          intro vertex _
          ring

theorem scoreCellOverlap_barycentric_eq {n m : ℕ} {V : Type*} [Fintype V]
    (bins : BinAssignment n m) (item : Fin m) (x : Convexity.StdSimplex ℝ V)
    (points : V → ScoreCellPoint n) :
    scoreCellOverlap bins item (fun slot side =>
      ∑ vertex, x.weights vertex * points vertex slot side) =
        ∑ vertex, x.weights vertex * scoreCellOverlap bins item (points vertex) := by
  unfold scoreCellOverlap
  calc
    _ = ∑ slot, ((∑ vertex, x.weights vertex *
          binClip item.val (bins slot true).val (points vertex slot true)) -
        (∑ vertex, x.weights vertex *
          binClip item.val (bins slot false).val (points vertex slot false))) := by
      apply Finset.sum_congr rfl
      intro slot _
      rw [binClip_barycentric item (bins slot true).val x
            (fun vertex => points vertex slot true),
        binClip_barycentric item (bins slot false).val x
            (fun vertex => points vertex slot false)]
    _ = (∑ slot, ∑ vertex, x.weights vertex *
          binClip item.val (bins slot true).val (points vertex slot true)) -
        (∑ slot, ∑ vertex, x.weights vertex *
          binClip item.val (bins slot false).val (points vertex slot false)) := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ vertex, ∑ slot, x.weights vertex *
          binClip item.val (bins slot true).val (points vertex slot true)) -
        (∑ vertex, ∑ slot, x.weights vertex *
          binClip item.val (bins slot false).val (points vertex slot false)) := by
          congr 1 <;> exact Finset.sum_comm
    _ = ∑ vertex, ((∑ slot, x.weights vertex *
          binClip item.val (bins slot true).val (points vertex slot true)) -
        (∑ slot, x.weights vertex *
          binClip item.val (bins slot false).val (points vertex slot false))) := by
      rw [← Finset.sum_sub_distrib]
    _ = ∑ vertex, x.weights vertex * scoreCellOverlap bins item (points vertex) := by
      apply Finset.sum_congr rfl
      intro vertex _
      rw [scoreCellOverlap, Finset.mul_sum]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]

theorem scoreCellOverlap_barycentric_mem {n m : ℕ} {V : Type*} [Fintype V]
    (bins : BinAssignment n m) (item : Fin m) (x : Convexity.StdSimplex ℝ V)
    (points : V → ScoreCellPoint n) (hpoints : ∀ vertex, InScoreCell bins (points vertex))
    {lower upper : ℝ}
    (hscores : ∀ vertex, scoreCellOverlap bins item (points vertex) ∈ Set.Icc lower upper) :
    scoreCellOverlap bins item (fun slot side =>
      ∑ vertex, x.weights vertex * points vertex slot side) ∈ Set.Icc lower upper := by
  have hmixed : InScoreCell bins (fun slot side =>
      ∑ vertex, x.weights vertex * points vertex slot side) := by
    intro slot side
    constructor
    · calc
        (bins slot side).val = ∑ vertex, x.weights vertex * (bins slot side).val := by
          rw [← Finset.sum_mul, x.total_of_fintype, one_mul]
        _ ≤ ∑ vertex, x.weights vertex * points vertex slot side := by
          exact Finset.sum_le_sum fun vertex _ =>
            mul_le_mul_of_nonneg_left (hpoints vertex slot side).1 (x.weights_nonneg vertex)
    · calc
        ∑ vertex, x.weights vertex * points vertex slot side ≤
            ∑ vertex, x.weights vertex * ((bins slot side).val + 1) := by
          exact Finset.sum_le_sum fun vertex _ =>
            mul_le_mul_of_nonneg_left (hpoints vertex slot side).2 (x.weights_nonneg vertex)
        _ = (bins slot side).val + 1 := by
          rw [← Finset.sum_mul, x.total_of_fintype, one_mul]
  have hoverlap : scoreCellOverlap bins item (fun slot side =>
        ∑ vertex, x.weights vertex * points vertex slot side) =
        ∑ vertex, x.weights vertex * scoreCellOverlap bins item (points vertex) :=
      scoreCellOverlap_barycentric_eq bins item x points
  rw [hoverlap]
  constructor
  · calc
      lower = ∑ vertex, x.weights vertex * lower := by
        rw [← Finset.sum_mul, x.total_of_fintype, one_mul]
      _ ≤ ∑ vertex, x.weights vertex * scoreCellOverlap bins item (points vertex) := by
        exact Finset.sum_le_sum fun vertex _ =>
          mul_le_mul_of_nonneg_left (hscores vertex).1 (x.weights_nonneg vertex)
  · calc
      ∑ vertex, x.weights vertex * scoreCellOverlap bins item (points vertex) ≤
          ∑ vertex, x.weights vertex * upper := by
        exact Finset.sum_le_sum fun vertex _ =>
          mul_le_mul_of_nonneg_left (hscores vertex).2 (x.weights_nonneg vertex)
      _ = upper := by
        rw [← Finset.sum_mul, x.total_of_fintype, one_mul]

end FairDivision.BF.Addendum.HeterogeneousTwoScoreCells
