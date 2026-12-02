import FairDivision.Cake.Probability.GridMoments
import FairDivision.Cake.Probability.CellSampling

/-!
# Owned cells of the sorted physical grid

With `n` sampled cuts there are `n + 1` cells. The grid inserts zero and one
around the sorted cuts. A point belongs to the cell indexed by the number of
cuts at or below it, so an internal boundary is owned by the cell on its right.
The last cell also owns one. The rank-gap convention used to compute moments
differs only at sampled cuts, which are null for an atomless valuation.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.GridCells

open MeasureTheory Set
open scoped BigOperators ENNReal Function unitInterval

/-- Sorted cuts, with the two endpoints inserted. -/
def grid {n : ℕ} (x : Fin n → I) (i : Fin (n + 2)) : I :=
  if h₀ : i.val = 0 then 0 else if h₁ : i.val = n + 1 then 1
  else x (Tuple.sort x ⟨i.val - 1, by omega⟩)

/-- Sorting the values in a finite tuple is measurable, including on ties. -/
theorem measurable_sortedTuple {n : ℕ} :
    Measurable (fun x : Fin n → I => x ∘ Tuple.sort x) := by
  intro s hs
  let sortedBy : Equiv.Perm (Fin n) → Set (Fin n → I) := fun perm => {x | Monotone (x ∘ perm)}
  have hchamber (perm : Equiv.Perm (Fin n)) : MeasurableSet (sortedBy perm) := by
    simp only [sortedBy, Monotone, ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (measurable_pi_apply (X := fun _ : Fin n => I) (perm i))
      (measurable_pi_apply (X := fun _ : Fin n => I) (perm j))
  have hrepr : (fun x : Fin n → I => x ∘ Tuple.sort x) ⁻¹' s =
      (⋃ perm : Equiv.Perm (Fin n), sortedBy perm ∩ (fun x : Fin n → I => x ∘ perm) ⁻¹' s) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, sortedBy, mem_ofPred_eq]
    constructor
    · exact fun hx => ⟨Tuple.sort x, Tuple.monotone_sort x, hx⟩
    · rintro ⟨perm, hperm, hx⟩
      exact (Tuple.comp_sort_eq_comp_iff_monotone.2 hperm) ▸ hx
  rw [hrepr]
  exact MeasurableSet.iUnion fun perm => (hchamber perm).inter
    ((Measurable.of_eval fun i => measurable_pi_apply (perm i)) hs)

/-- The two outer endpoints are inserted at fixed coordinates. -/
theorem measurable_grid {n : ℕ} : Measurable (grid (n := n)) := by
  apply Measurable.of_eval
  intro i
  by_cases h0 : i.val = 0
  · simp [grid, h0]
  · by_cases h1 : i.val = n + 1
    · simp [grid, h1]
    · have hi : i.val - 1 < n := by omega
      simpa only [grid, dite_eq_right h0, dite_eq_right h1, Function.comp_def] using
        (measurable_pi_apply (⟨i.val - 1, hi⟩ : Fin n)).comp measurable_sortedTuple

@[simp] theorem grid_zero {n : ℕ} (x : Fin n → I) : grid x 0 = 0 := by
  simp [grid]

@[simp] theorem grid_last {n : ℕ} (x : Fin n → I) : grid x (Fin.last (n + 1)) = 1 := by
  simp [grid]

private theorem grid_at {n : ℕ} (x : Fin n → I) (i : Fin (n + 2))
    (h₀ : i.val ≠ 0) (h₁ : i.val ≠ n + 1) :
    grid x i = x (Tuple.sort x ⟨i.val - 1, by omega⟩) := by
  simp [grid, h₀, h₁]

@[simp] theorem grid_internal {n : ℕ} (x : Fin n → I) (i : Fin n) :
    grid x i.succ.castSucc = x (Tuple.sort x i) := by
  have h : i.succ.castSucc.val ≠ n + 1 := by simp; omega
  rw [grid_at x _ (by simp) h]
  congr 2

/-- The internal grid boundaries are exactly the sampled points. -/
theorem internal_range {n : ℕ} (x : Fin n → I) :
    (range fun i : Fin n => grid x i.succ.castSucc) = range x := by
  ext y
  simp only [mem_range, grid_internal]
  exact ⟨fun ⟨i, hi⟩ => ⟨Tuple.sort x i, hi⟩,
    fun ⟨i, hi⟩ => ⟨(Tuple.sort x).symm i, by simpa using hi⟩⟩

/-- Distinct interior cuts give a strictly increasing grid. -/
theorem strictMono_grid {n : ℕ} (x : Fin n → I) (hd : Function.Injective x)
    (hi : ∀ i, (0 : I) < x i ∧ x i < 1) : StrictMono (grid x) := by
  have hs : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hd.comp (Tuple.sort x).injective)
  intro i j hij
  change i.val < j.val at hij
  have hj₀ : j.val ≠ 0 := by omega
  have hi₁ : i.val ≠ n + 1 := by omega
  by_cases hi₀ : i.val = 0
  · have hiz : i = 0 := Fin.ext (by simpa using hi₀)
    rw [hiz, grid_zero]
    by_cases hj₁ : j.val = n + 1
    · have hjl : j = Fin.last (n + 1) := Fin.ext hj₁
      rw [hjl, grid_last]
      exact zero_lt_one
    · rw [grid_at x j hj₀ hj₁]
      exact (hi _).1
  · rw [grid_at x i hi₀ hi₁]
    by_cases hj₁ : j.val = n + 1
    · have hjl : j = Fin.last (n + 1) := Fin.ext hj₁
      rw [hjl, grid_last]
      exact (hi _).2
    · rw [grid_at x j hj₀ hj₁]
      exact hs (show i.val - 1 < j.val - 1 by omega)

/-- Each internal cell is left-closed and right-open; the last is closed. -/
def ownedCell {n : ℕ} (x : Fin n → I) (j : Fin (n + 1)) : Set I :=
  if j.val = n then Icc (grid x j.castSucc) (grid x j.succ)
  else Ico (grid x j.castSucc) (grid x j.succ)

/-- The closed interval evaluated by an RW query for a cell. -/
def closedCell {n : ℕ} (x : Fin n → I) (j : Fin (n + 1)) : Set I :=
  Icc (grid x j.castSucc) (grid x j.succ)

/-- Number of cuts at or below the point, giving its unique owning cell. -/
def cellIndex {n : ℕ} (x : Fin n → I) (y : I) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i => x i ≤ y).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Finset.univ.filter fun i => x i ≤ y))⟩

private theorem sorted_le_iff {n : ℕ} (x : Fin n → I) (y : I) (i : Fin n) :
    x (Tuple.sort x i) ≤ y ↔ i.val < (cellIndex x y).val := by
  let s := Finset.univ.filter fun i => x (Tuple.sort x i) ≤ y
  have hc : s.card = (cellIndex x y).val :=
    Finset.card_bijective (s := s) (t := Finset.univ.filter fun i => x i ≤ y)
      (Tuple.sort x) (Tuple.sort x).bijective (by simp [s])
  rw [← hc]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).symm

private theorem left_le_iff {n : ℕ} (x : Fin n → I) (j : Fin (n + 1)) (y : I) :
    grid x j.castSucc ≤ y ↔ j.val ≤ (cellIndex x y).val := by
  by_cases h : j.val = 0
  · simp [grid, h]
  · have hlast : j.castSucc.val ≠ n + 1 := j.isLt.ne
    rw [grid_at x j.castSucc h hlast, sorted_le_iff x y]
    change j.val - 1 < (cellIndex x y).val ↔ _
    omega

private theorem right_mem_iff {n : ℕ} (x : Fin n → I) (j : Fin (n + 1)) (y : I)
    (hj : j.val ≠ n) : y < grid x j.succ ↔ (cellIndex x y).val ≤ j.val := by
  have hlast : j.succ.val ≠ n + 1 := by simp; omega
  rw [grid_at x j.succ (by simp) hlast, ← not_le, sorted_le_iff x y]
  change ¬ (j.val + 1 - 1 < (cellIndex x y).val) ↔ _
  omega

/-- Exact membership, including the ownership of every boundary point. -/
theorem mem_ownedCell_iff {n : ℕ} (x : Fin n → I) (j : Fin (n + 1)) (y : I) :
    y ∈ ownedCell x j ↔ cellIndex x y = j := by
  by_cases hj : j.val = n
  · have hjlast : j.succ = Fin.last (n + 1) := Fin.ext (by simp [hj])
    rw [ownedCell, ite_eq_left hj, mem_Icc, left_le_iff, hjlast, grid_last]
    rw [Fin.ext_iff]
    have hle := Nat.le_of_lt_succ (cellIndex x y).isLt
    exact ⟨fun h => by omega, fun h => ⟨by omega, unitInterval.le_one'⟩⟩
  · rw [ownedCell, ite_eq_right hj, mem_Ico, left_le_iff, right_mem_iff x j y hj, Fin.ext_iff]
    omega

/-- Exact partition, even on tied or endpoint samples (some cells may be empty). -/
theorem ownedCell_partition {n : ℕ} (x : Fin n → I) (y : I) :
    ∃! j, y ∈ ownedCell x j :=
  ⟨cellIndex x y, (mem_ownedCell_iff x _ y).mpr rfl,
    fun j hj => ((mem_ownedCell_iff x j y).mp hj).symm⟩

theorem cellIndex_fiber {n : ℕ} (x : Fin n → I) (j : Fin (n + 1)) :
    cellIndex x ⁻¹' {j} = ownedCell x j := by
  ext y
  exact (mem_ownedCell_iff x j y).symm

theorem measurableSet_ownedCell {n : ℕ} (x : Fin n → I) (j : Fin (n + 1)) :
    MeasurableSet (ownedCell x j) := by
  unfold ownedCell
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

/-- The fixed-grid cell map usable by the smoothed suggestion law. -/
theorem measurable_cellIndex {n : ℕ} (x : Fin n → I) : Measurable (cellIndex x) := by
  apply measurable_to_countable'
  intro j
  rw [cellIndex_fiber]
  exact measurableSet_ownedCell x j

/-- A closed eval query measures exactly the owned cell for atomless measures. -/
theorem measure_closedCell_eq_ownedCell {n : ℕ} (μ : Measure I) [NullSingletonClass μ]
    (x : Fin n → I) (j : Fin (n + 1)) : μ (closedCell x j) = μ (ownedCell x j) := by
  unfold closedCell ownedCell
  split_ifs
  · rfl
  · exact (measure_congr Ico_ae_eq_Icc).symm

/-- The right-owned cell and the strict-rank gap differ only on cut points. -/
theorem ownedCell_ae_eq_gap {n : ℕ} (μ : Measure I) [NullSingletonClass μ]
    (x : Fin n → I) (j : Fin (n + 1)) : ownedCell x j =ᵐ[μ] GridMoments.gap x j := by
  rw [← cellIndex_fiber]
  apply CellSampling.ae_fibers_of_finite_exceptions μ _ _ (range x) (finite_range x)
  intro k y hy
  rw [Fin.ext_iff]
  change (Finset.univ.filter fun i => x i ≤ y).card = k.val ↔
    (Finset.univ.filter fun i => x i < y).card = k.val
  have heq : (Finset.univ.filter fun i => x i ≤ y) = Finset.univ.filter fun i => x i < y := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne h (fun hxy => hy ⟨i, hxy⟩), le_of_lt⟩
  rw [heq]

theorem measurable_ownedCell_mass {n : ℕ} (μ : Measure I) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (j : Fin (n + 1)) : Measurable (fun x : Fin n → I => μ (ownedCell x j)) := by
  simp_rw [measure_congr (ownedCell_ae_eq_gap μ _ j)]
  exact GridMoments.measurable_gap_mass μ j

/-- Exact third moment of each physical cell, using the three-probe rank law. -/
theorem ownedCell_third_moment {n : ℕ} (μ : Measure I) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (j : Fin (n + 1)) :
    (∫⁻ x, (μ (ownedCell x j))^3 ∂GridMoments.iid μ (Fin n)) =
      (((n + 3).choose 3 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp_rw [measure_congr (ownedCell_ae_eq_gap μ _ j)]
  exact GridMoments.rank_grid_moments μ j

/-- Every sampled grid is strict almost surely under an atomless iid law. -/
theorem ae_strictMono_grid {n : ℕ} (μ : Measure I) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x : Fin n → I ∂GridMoments.iid μ (Fin n), StrictMono (grid x) := by
  have hne (z : I) : ∀ᵐ x : Fin n → I ∂GridMoments.iid μ (Fin n), ∀ i, x i ≠ z :=
    Filter.eventually_all.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => μ) i z
  filter_upwards [GridMoments.ae_injective_iid (ι := Fin n) μ, hne 0, hne 1] with x hx h0 h1
  exact strictMono_grid x hx fun i =>
    ⟨unitInterval.pos_iff_ne_zero.mpr (h0 i), unitInterval.lt_one_iff_ne_one.mpr (h1 i)⟩

end FairDivision.Cake.GridCells
