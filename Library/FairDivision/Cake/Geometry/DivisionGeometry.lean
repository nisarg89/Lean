import FairDivision.Cake.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Measurable pieces, endpoint sets, and rational windows in finite cake divisions. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.DivisionGeometry

open MeasureTheory Set
open scoped ENNReal BigOperators

def Window (a b : ℚ) : Set Point := {x | (a : ℝ) < x.val ∧ x.val < (b : ℝ)}

theorem measurableSet_interval (I : Interval) : MeasurableSet I.points := by
  rcases I with ⟨l, r, e, f⟩
  cases e <;> cases f
  · exact (measurableSet_Ioi : MeasurableSet (Ioi l)).inter measurableSet_Iio
  · exact (measurableSet_Ioi : MeasurableSet (Ioi l)).inter measurableSet_Iic
  · exact (measurableSet_Ici : MeasurableSet (Ici l)).inter measurableSet_Iio
  · exact (measurableSet_Ici : MeasurableSet (Ici l)).inter measurableSet_Iic

theorem measurableSet_piece {n : ℕ} (D : Division n) (i : Agent n) :
    MeasurableSet (D.piece i) := by
  apply MeasurableSet.iUnion
  intro j
  by_cases h : (D.2 j).1 = i
  · simpa [h] using measurableSet_interval (D.2 j).2
  · simp [h]

theorem complete_pairwise {n : ℕ} (D : Division n) (hD : D.Complete) :
    Pairwise (Function.onFun Disjoint D.piece) := by
  intro i k hik
  apply Set.disjoint_left.2
  intro x hxi hxk
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxi
  obtain ⟨l, hl⟩ := mem_iUnion.mp hxk
  split at hj <;> split at hl <;> try contradiction
  rename_i hi hk
  obtain ⟨_, _, hu⟩ := hD x
  have h : j = l := (hu j hj).trans (hu l hl).symm
  exact hik (hi.symm.trans ((congrArg (fun a => (D.2 a).1) h).trans hk))

theorem complete_cover {n : ℕ} (D : Division n) (hD : D.Complete) :
    (⋃ i, D.piece i) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨j, hj, _⟩ := hD x
  exact mem_iUnion.2 ⟨(D.2 j).1, mem_iUnion.2 ⟨j, by simpa using hj⟩⟩

private def side (x a : ℝ) : Set ℝ := if x < a then Iio a else Ioi a

private theorem isOpen_side (x a : ℝ) : IsOpen (side x a) := by
  unfold side
  split
  · exact isOpen_Iio
  · exact isOpen_Ioi

private theorem mem_side_self {x a : ℝ} (hne : x ≠ a) : x ∈ side x a := by
  obtain hx | hx := lt_or_gt_of_ne hne
  · simp [side, hx]
  · simp [side, hx, not_lt_of_gt hx]

private theorem side_comparisons {x y a : ℝ} (hne : x ≠ a) (hy : y ∈ side x a) :
    (a ≤ y ↔ a ≤ x) ∧ (a < y ↔ a < x) ∧ (y ≤ a ↔ x ≤ a) ∧ (y < a ↔ x < a) := by
  obtain hx | hx := lt_or_gt_of_ne hne
  · have hy' : y < a := by simpa [side, hx] using hy
    simp [hx, hy', hx.le, hy'.le, not_le_of_gt hx, not_le_of_gt hy', not_lt_of_gt hx,
      not_lt_of_gt hy']
  · have hy' : a < y := by simpa [side, not_lt_of_gt hx] using hy
    simp [hx, hy', hx.le, hy'.le, not_le_of_gt hx, not_le_of_gt hy', not_lt_of_gt hx,
      not_lt_of_gt hy']

private theorem interval_mem_iff_of_same_sides (I : Interval) {x y : Point}
    (hl : x ≠ I.1) (hr : x ≠ I.2.1)
    (hyl : y.val ∈ side x.val I.1.val) (hyr : y.val ∈ side x.val I.2.1.val) :
    y ∈ I.points ↔ x ∈ I.points := by
  rcases I with ⟨l, r, e, f⟩
  have left := side_comparisons (fun he => hl (Subtype.ext he)) hyl
  have right := side_comparisons (fun he => hr (Subtype.ext he)) hyr
  change ((if e then l.val ≤ y.val else l.val < y.val) ∧
          (if f then y.val ≤ r.val else y.val < r.val)) ↔
         ((if e then l.val ≤ x.val else l.val < x.val) ∧
          (if f then x.val ≤ r.val else x.val < r.val))
  rw [left.1, left.2.1, right.2.2.1, right.2.2.2]

/-- Away from the finitely many endpoints, the whole ownership pattern is constant
on some rational open interval around the point. -/
private theorem stable_window {n : ℕ} (D : Division n) (x : Point)
    (h0 : 0 < x.val) (h1 : x.val < 1)
    (hl : ∀ j, x ≠ (D.2 j).2.1) (hr : ∀ j, x ≠ (D.2 j).2.2.1) :
    ∃ a b : ℚ, 0 < a ∧ a < b ∧ b < 1 ∧
      x ∈ Window a b ∧ ∀ y ∈ Window a b, ∀ i, y ∈ D.piece i ↔ x ∈ D.piece i := by
  let U := ⋂ j : Fin D.1, side x.val (D.2 j).2.1.val ∩ side x.val (D.2 j).2.2.1.val
  have hU : IsOpen U := isOpen_iInter_of_finite
    (fun _ => (isOpen_side _ _).inter (isOpen_side _ _))
  have hx : x.val ∈ U := mem_iInter.2 fun j =>
    ⟨mem_side_self (fun h => hl j (Subtype.ext h)),
      mem_side_self (fun h => hr j (Subtype.ext h))⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x.val hx
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (max_lt h0 (show x.val - ε < x.val by linarith))
  obtain ⟨b, hxb, hb⟩ := exists_rat_btwn (lt_min h1 (show x.val < x.val + ε by linarith))
  refine ⟨a, b, ?_, ?_, ?_, ⟨hax, hxb⟩, ?_⟩
  · exact_mod_cast (lt_of_le_of_lt (le_max_left 0 (x.val - ε)) ha)
  · exact_mod_cast hax.trans hxb
  · exact_mod_cast (hb.trans_le (min_le_left 1 (x.val + ε)))
  intro y hy i
  have hy' : y.val ∈ Metric.ball x.val ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hya : (a : ℝ) < y.val := hy.1
    have hyb : y.val < (b : ℝ) := hy.2
    have hax' := (le_max_right 0 (x.val - ε)).trans_lt ha
    have hbx' := hb.trans_le (min_le_right 1 (x.val + ε))
    constructor <;> linarith
  have hmem := mem_iInter.mp (hball hy')
  simp only [Division.piece, mem_iUnion]
  apply exists_congr
  intro j
  split
  · exact interval_mem_iff_of_same_sides _ (hl j) (hr j) (hmem j).1 (hmem j).2
  · rfl

theorem exists_window_off_endpoints {n : ℕ} (D : Division n)
    (s : Set Point) (hs : 0 < (volume : Measure Point).real s) :
    ∃ x ∈ s, ∃ a b : ℚ, 0 < a ∧ a < b ∧ b < 1 ∧
      x ∈ Window a b ∧ ∀ y ∈ Window a b, ∀ i, y ∈ D.piece i ↔ x ∈ D.piece i := by
  let endpoints : Set Point :=
    ({0, 1} : Set Point) ∪ (range (fun j => (D.2 j).2.1) ∪ range (fun j => (D.2 j).2.2.1))
  have hfinite : endpoints.Finite :=
    (finite_singleton 1 |>.insert 0).union ((finite_range _).union (finite_range _))
  have hzero : (volume : Measure Point).real endpoints = 0 := by
    simp [measureReal_def, hfinite.measure_zero (volume : Measure Point)]
  have hpos : 0 < (volume : Measure Point).real (s \ endpoints) := by
    rwa [measureReal_sdiff_null hzero]
  obtain ⟨x, hx, hxe⟩ : (s \ endpoints).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h] at hpos
    simp at hpos
  have h0 : 0 < x.val := by
    refine lt_of_le_of_ne x.property.1 fun he => ?_
    apply hxe
    exact Or.inl (Or.inl (Subtype.ext he.symm))
  have h1 : x.val < 1 := by
    refine lt_of_le_of_ne x.property.2 fun he => ?_
    apply hxe
    exact Or.inl (Or.inr (Subtype.ext he))
  exact ⟨x, hx, stable_window D x h0 h1
    (fun j h => hxe (Or.inr (Or.inl ⟨j, h.symm⟩)))
    (fun j h => hxe (Or.inr (Or.inr ⟨j, h.symm⟩)))⟩

def endpoints {n : ℕ} (D : Division n) : Finset Point :=
  Finset.univ.biUnion fun j : Fin D.1 => {(D.2 j).2.1, (D.2 j).2.2.1}

end FairDivision.Cake.DivisionGeometry
