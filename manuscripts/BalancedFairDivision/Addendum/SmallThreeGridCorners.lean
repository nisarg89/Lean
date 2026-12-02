import BalancedFairDivision.Addendum.SmallThreeGridChoices
import BalancedFairDivision.Addendum.SmallThreeGridArithmetic

/-! The four floor/ceiling corners of the active source plane. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeGridCorners

open FairDivision.Topology
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallThreeGridModel SmallThreeGridRows SmallThreeGridChoices
open scoped BigOperators

theorem sourceChoice_bounds {m : ℕ} (hm : 0 < m) {x : slice 3} (R : RowCoordinates x) (s : Fin 3) :
    0 ≤ sourceChoice m R s ∧ sourceChoice m R s < (m : ℝ) := by
  have mPos : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases single : R.first s = R.last s
  · simpa [sourceChoice, single] using mPos
  · have nonneg (c : Slot 3) : 0 ≤ scaled m x (s, c) := by
      unfold scaled
      exact mul_nonneg (by positivity) (x.val.property.1 _)
    have inLast : (s, R.last s) ∈ finiteSimplexSupport x.val :=
      (R.supported s (R.last s)).mpr (Or.inr rfl)
    have lastPositive : 0 < x.val.val (s, R.last s) :=
      (mem_finiteSimplexSupport_iff _ _).mp inLast
    have scaledPositive : 0 < scaled m x (s, R.last s) := by
      unfold scaled
      positivity
    have together : scaled m x (s, R.first s) + scaled m x (s, R.last s) ≤ m := by
      calc
        _ = ∑ c ∈ ({R.first s, R.last s} : Finset (Slot 3)), scaled m x (s, c) :=
          (Finset.sum_pair single).symm
        _ ≤ ∑ c : Slot 3, scaled m x (s, c) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => nonneg c)
        _ = _ := scaled_row_total m x s
    rw [sourceChoice, ite_eq_right single]
    exact ⟨nonneg _, by linarith⟩

noncomputable def lowerChoice (m : ℕ) {x : slice 3} (R : RowCoordinates x) (s : Fin 3) : ℕ :=
  ⌊sourceChoice m R s⌋₊

private theorem lowerChoice_lt {m : ℕ} (hm : 0 < m) {x : slice 3} (R : RowCoordinates x)
    (s : Fin 3) : lowerChoice m R s < m := by
  by_contra! large
  have castLarge : (m : ℝ) ≤ lowerChoice m R s := by exact_mod_cast large
  have castFloor : (lowerChoice m R s : ℝ) ≤ sourceChoice m R s :=
    Nat.floor_le (sourceChoice_bounds hm R s).1
  exact (not_lt_of_ge (castLarge.trans castFloor)) (sourceChoice_bounds hm R s).2

def cornerIndex {x : slice 3} (R : RowCoordinates x) (u v : Fin 3) : Finset (Fin 2 × Fin 2) :=
  Finset.univ.filter fun bits =>
    (R.first u = R.last u → bits.1 = 0) ∧ (R.first v = R.last v → bits.2 = 0)

private def offset (u v : Fin 3) (bits : Fin 2 × Fin 2) (s : Fin 3) : ℕ :=
  if s = u then bits.1.val else if s = v then bits.2.val else 0

private noncomputable def cornerChoices {m : ℕ} (hm : 0 < m) {x : slice 3} (R : RowCoordinates x)
    (u v : Fin 3) (bits : Fin 2 × Fin 2) (s : Fin 3) : Fin (m + 1) := by
  have offsetLE : offset u v bits s ≤ 1 := by
    unfold offset
    split_ifs
    · exact Nat.le_of_lt_succ bits.1.isLt
    · exact Nat.le_of_lt_succ bits.2.isLt
    · decide
  have first := lowerChoice_lt hm R s
  exact ⟨lowerChoice m R s + offset u v bits s, by omega⟩

noncomputable def gridCorner {m : ℕ} (hm : 0 < m) {x : slice 3} (R : RowCoordinates x)
    (u v : Fin 3) (bits : Fin 2 × Fin 2) : GridVertex m :=
  gridFromChoices R (cornerChoices hm R u v bits)

theorem gridCorner_values {m : ℕ} (hm : 0 < m) {x : slice 3} (R : RowCoordinates x)
    {u v : Fin 3} (different : u ≠ v) {bits : Fin 2 × Fin 2} (valid : bits ∈ cornerIndex R u v) :
    (gridChoice R (gridCorner hm R u v bits) u).val = lowerChoice m R u + bits.1.val ∧
    (gridChoice R (gridCorner hm R u v bits) v).val = lowerChoice m R v + bits.2.val := by
  have restrictions := (Finset.mem_filter.mp valid).2
  simp only [gridCorner, gridFromChoices_choice]
  constructor
  · by_cases single : R.first u = R.last u
    · simp [single, lowerChoice, sourceChoice, restrictions.1 single]
    · simp [single, cornerChoices, offset]
  · by_cases single : R.first v = R.last v
    · simp [single, lowerChoice, sourceChoice, restrictions.2 single]
    · simp [single, cornerChoices, offset, different.symm]

theorem gridCorner_injOn {m : ℕ} (hm : 0 < m) {x : slice 3} (R : RowCoordinates x)
    {u v : Fin 3} (different : u ≠ v) :
    (cornerIndex R u v : Set (Fin 2 × Fin 2)).InjOn (gridCorner hm R u v) := by
  intro a ha b hb equal
  have first := congrArg (fun k => (gridChoice R k u).val) equal
  have second := congrArg (fun k => (gridChoice R k v).val) equal
  rw [(gridCorner_values hm R different ha).1, (gridCorner_values hm R different hb).1] at first
  rw [(gridCorner_values hm R different ha).2, (gridCorner_values hm R different hb).2] at second
  exact Prod.ext (Fin.ext (Nat.add_left_cancel first)) (Fin.ext (Nat.add_left_cancel second))

theorem gridCorner_complete {m : ℕ} (hm : 0 < m) {x : slice 3} (R : RowCoordinates x)
    {u v : Fin 3} (different : u ≠ v) (others : ∀ s, s ≠ u → s ≠ v → R.first s = R.last s)
    (k : GridVertex m) (supported : gridSupport k.val ⊆ finiteSimplexSupport x.val)
    (uNear : (gridChoice R k u).val = lowerChoice m R u ∨
      (gridChoice R k u).val = lowerChoice m R u + 1)
    (vNear : (gridChoice R k v).val = lowerChoice m R v ∨
      (gridChoice R k v).val = lowerChoice m R v + 1) :
    ∃ bits ∈ cornerIndex R u v, gridCorner hm R u v bits = k := by
  have bitFor (s : Fin 3) (either : (gridChoice R k s).val = lowerChoice m R s ∨
      (gridChoice R k s).val = lowerChoice m R s + 1) :
      ∃ b : Fin 2, (gridChoice R k s).val = lowerChoice m R s + b.val := by
    rcases either with low | high
    · exact ⟨0, low⟩
    · exact ⟨1, high⟩
  obtain ⟨i, hi⟩ := bitFor u uNear
  obtain ⟨j, hj⟩ := bitFor v vNear
  refine ⟨(i, j), ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro single
      apply Fin.ext
      simpa [gridChoice, lowerChoice, sourceChoice, single] using hi.symm
    · intro single
      apply Fin.ext
      simpa [gridChoice, lowerChoice, sourceChoice, single] using hj.symm
  · have coordinates : cornerChoices hm R u v (i, j) = gridChoice R k := by
      funext s
      apply Fin.ext
      by_cases isU : s = u
      · subst s
        simpa [cornerChoices, offset] using hi.symm
      · by_cases isV : s = v
        · subst s
          simpa [cornerChoices, offset, different.symm] using hj.symm
        · have single := others s isU isV
          simp [cornerChoices, offset, isU, isV, gridChoice, lowerChoice, sourceChoice, single]
    unfold gridCorner
    rw [coordinates, gridFromChoices_roundtrip R k supported]


end FairDivision.BF.Addendum.SmallThreeGridCorners
