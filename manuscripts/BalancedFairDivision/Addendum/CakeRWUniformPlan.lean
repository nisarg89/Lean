import BalancedFairDivision.Addendum.CakeGridPlanExistence
import BalancedFairDivision.Addendum.CakeQueryUpper

/-!
# Valuation-independent grid plans for the identical-cake query upper bound

For identical valuations, the cut-replacement plan of `CakeGridPlanExistence`
enters the protocol only through the grid values `v([0, k/cells])`. This module
packages the plan as a function of those grid values: `exists_uniform_grid_plan`
gives one labeled grid datum `Φ G` for each grid vector `G`, and every valuation
`v` with grid vector `G` satisfies the labeled contract with that datum.
-/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.CakeRWUniformPlan

open Set
open FairDivision.BF.Addendum CakeQueryModel CakeGridQueryAssembly CakeGridInterpolation
open FairDivision.BF.Addendum.CakeQueryUpper
open BalancedFairDivision.Addendum.CakeGridPlanExistence
open BalancedFairDivision.Addendum.CakePhysicalPieces
open BalancedFairDivision.Addendum.CakeIdenticalExistence
open scoped BigOperators

/-- The grid point with index `index` in the uniform `cells`-cell grid. -/
noncomputable def gridPoint (cells index : ℕ) (positive : 0 < cells) (hi : index ≤ cells) :
    Point := ⟨grid cells index, by
  have hc : (0 : ℝ) < cells := by exact_mod_cast positive
  exact ⟨by unfold grid; positivity, (div_le_iff₀ hc).mpr (by simpa using (Nat.cast_le.mpr hi :
    (index : ℝ) ≤ cells))⟩⟩

/-- The cell of a point of the cake in the uniform `cells`-cell grid. -/
noncomputable def pointCell (cells : ℕ) (positive : 0 < cells) (point : Point) : Fin cells :=
  ⟨min ⌊(cells : ℝ) * point.val⌋₊ (cells - 1),
    lt_of_le_of_lt (min_le_right _ _) (by omega)⟩

theorem pointCell_mono {cells : ℕ} (positive : 0 < cells) :
    Monotone (pointCell cells positive) := by
  intro first second hle
  have hle' : first.val ≤ second.val := hle
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg cells))) le_rfl

theorem pointCell_mem {cells : ℕ} (positive : 0 < cells) (point : Point) :
    point.val ∈ Icc (grid cells (pointCell cells positive point).val)
      (grid cells ((pointCell cells positive point).val + 1)) := by
  let scaled := (cells : ℝ) * point.val
  let index := min ⌊scaled⌋₊ (cells - 1)
  have hc : (0 : ℝ) < cells := by exact_mod_cast positive
  change ((index : ℝ) / cells ≤ point.val) ∧ (point.val ≤ ((index + 1 : ℕ) : ℝ) / cells)
  constructor
  · apply (div_le_iff₀ hc).mpr
    rw [mul_comm]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (mul_nonneg hc.le point.property.1))
  · apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    by_cases hfloor : ⌊scaled⌋₊ ≤ cells - 1
    · rw [show index = ⌊scaled⌋₊ from min_eq_left hfloor, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one scaled).le
    · rw [show index = cells - 1 from min_eq_right (le_of_not_ge hfloor),
        show cells - 1 + 1 = cells by omega]
      exact mul_le_of_le_one_right hc.le point.property.2

/-- The uniform grid plan for the cuts `cuts`; its interpolation uses the grid values
of `valuation` only. -/
noncomputable def uniformPlan {slots cells : ℕ} (positive : 0 < cells)
    (valuation : Valuation) (cuts : Fin (slots + 1) → Point) :
    GridPlan (Fin (slots + 1)) (Fin cells) where
  original := cuts
  cell := pointCell cells positive ∘ cuts
  lower := fun cell => gridPoint cells cell.val positive cell.isLt.le
  upper := fun cell => gridPoint cells (cell.val + 1) positive cell.isLt
  interpolated := interpolate cells (valuation.value 0)
  internal := Finset.Ioo 0 (Fin.last slots)

theorem uniformPlan_valid {slots cells : ℕ} (positive : 0 < cells)
    (valuation : Valuation) (cuts : Fin (slots + 1) → Point) (mono : Monotone cuts)
    (hstart : (cuts 0 : ℝ) = 0) (hfinish : (cuts (Fin.last slots) : ℝ) = 1) :
    (uniformPlan positive valuation cuts).Valid valuation := by
  let plan := uniformPlan positive valuation cuts
  have cumulative_mono : Monotone (valuation.value 0) :=
    fun _ _ hle => valuation.value_mono le_rfl hle
  have lowerMatch (cell : Fin cells) : valuation.value 0 (plan.lower cell) =
      plan.interpolated (plan.lower cell) :=
    (interpolate_at_grid positive cell.isLt.le (valuation.value 0)).symm
  have upperMatch (cell : Fin cells) : valuation.value 0 (plan.upper cell) =
      plan.interpolated (plan.upper cell) :=
    (interpolate_at_grid positive cell.isLt (valuation.value 0)).symm
  have inCell (index : Fin (slots + 1)) : (plan.original index : ℝ) ∈
      Icc (plan.lower (plan.cell index) : ℝ) (plan.upper (plan.cell index) : ℝ) :=
    pointCell_mem positive (cuts index)
  refine ⟨mono, (pointCell_mono positive).comp mono, ?_,
    monotone_interpolate cells cumulative_mono, inCell, lowerMatch, upperMatch, ?_⟩
  · intro first second hlt
    exact grid_monotone cells (show first.val + 1 ≤ second.val from hlt)
  · intro index hnot
    have hmem := inCell index
    by_cases hin : index ∈ plan.internal
    · by_cases hlo : plan.original index = plan.lower (plan.cell index)
      · exact Or.inl hlo
      by_cases hhi : plan.original index = plan.upper (plan.cell index)
      · exact Or.inr (Or.inl hhi)
      right; right
      have hle := cumulative_mono (grid_monotone cells (Nat.le_succ (plan.cell index).val))
      rw [← lowerMatch, ← upperMatch]
      apply le_antisymm hle
      by_contra! hstrict
      have hinterior : (plan.original index : ℝ) ∈
          Ioo (plan.lower (plan.cell index) : ℝ) (plan.upper (plan.cell index) : ℝ) :=
        ⟨lt_of_le_of_ne hmem.1 (fun eq => hlo (Subtype.ext eq.symm)),
          lt_of_le_of_ne hmem.2 (fun eq => hhi (Subtype.ext eq))⟩
      have htarget := interpolate_strictly_inside_cell (plan.cell index).isLt hinterior hstrict
      apply hnot
      refine ⟨hin, ?_⟩
      change plan.interpolated (plan.lower (plan.cell index)) < plan.target index ∧
        plan.target index < plan.interpolated (plan.upper (plan.cell index))
      rw [← lowerMatch, ← upperMatch]
      exact htarget
    · have hend : index = 0 ∨ index = Fin.last slots := by
        by_contra! hne
        exact hin (Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne (Fin.zero_le index) hne.1.symm,
          lt_of_le_of_ne (Fin.le_last index) hne.2⟩)
      rcases hend with rfl | rfl
      · left
        apply Subtype.ext
        exact le_antisymm (hstart ▸ (plan.lower (plan.cell 0)).property.1) hmem.1
      · right; left
        apply Subtype.ext
        exact le_antisymm hmem.2 (hfinish ▸ (plan.upper (plan.cell (Fin.last slots))).property.2)

/-- Every cell endpoint of the plan is a grid point of the uniform grid. -/
def IsGridPlan {slots cells : ℕ} (plan : GridPlan (Fin (slots + 1)) (Fin cells)) : Prop :=
  ∀ cell : Fin cells,
    (plan.lower cell : ℝ) = grid cells cell.val ∧ (plan.upper cell : ℝ) = grid cells (cell.val + 1)

theorem uniformPlan_isGridPlan {slots cells : ℕ} (positive : 0 < cells)
    (valuation : Valuation) (cuts : Fin (slots + 1) → Point) :
    IsGridPlan (uniformPlan positive valuation cuts) :=
  fun _ => ⟨rfl, rfl⟩

/-- A labeled contract transfers to any valuation with the same grid values, since
the plan's endpoints are grid points and its interpolation is fixed by the plan. -/
theorem labeledGridContract_of_grid_agree {n slots cells : ℕ} {label : Fin slots → Fin n}
    {plan : GridPlan (Fin (slots + 1)) (Fin cells)} (ongrid : IsGridPlan plan)
    {source target : Valuation}
    (agree : ∀ k : ℕ, k ≤ cells → source.value 0 (grid cells k) = target.value 0 (grid cells k))
    {epsilon commonValue : ℝ}
    (h : LabeledGridContract label plan source epsilon commonValue) :
    LabeledGridContract label plan target epsilon commonValue := by
  have lowerAgree (cell : Fin cells) :
      target.value 0 (plan.lower cell : ℝ) = source.value 0 (plan.lower cell : ℝ) := by
    rw [(ongrid cell).1]
    exact (agree cell.val cell.isLt.le).symm
  have upperAgree (cell : Fin cells) :
      target.value 0 (plan.upper cell : ℝ) = source.value 0 (plan.upper cell : ℝ) := by
    rw [(ongrid cell).2]
    exact (agree (cell.val + 1) cell.isLt).symm
  refine ⟨?_, h.width, h.start, h.finish, h.start_fixed, h.finish_fixed, h.internal_count,
    h.two, h.length_eq, h.value_eq⟩
  exact
    { original_mono := h.valid.original_mono
      cell_mono := h.valid.cell_mono
      separated := h.valid.separated
      interpolated_mono := h.valid.interpolated_mono
      in_cell := h.valid.in_cell
      lower_match := fun cell => (lowerAgree cell).trans (h.valid.lower_match cell)
      upper_match := fun cell => (upperAgree cell).trans (h.valid.upper_match cell)
      fixed_geometry := h.valid.fixed_geometry }

theorem endpointScore_value_zero (valuation : Valuation)
    (ends : {ends : Endpoints // Ordered ends}) :
    endpointScore (valuation.value 0) ends.val = endpointValue valuation ends.val := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ends.property
  have first := valuation.value_add h0 h1
  have second := valuation.value_add (h0.trans (h1.trans h2)) h3
  rw [endpointScore, Fin.sum_univ_two, endpointValue]
  change (valuation.value 0 ends.val.2.1 - valuation.value 0 ends.val.1) +
      (valuation.value 0 ends.val.2.2.2 - valuation.value 0 ends.val.2.2.1) =
    valuation.value ends.val.1 ends.val.2.1 + valuation.value ends.val.2.2.1 ends.val.2.2.2
  linarith

theorem endpointScore_grid_shift (valuation : Valuation) {cells : ℕ} (positive : 0 < cells)
    (ends : {ends : Endpoints // Ordered ends}) :
    endpointScore (interpolate cells (valuation.value 0)) ends.val =
      endpointScore ((interpolatedValuation valuation positive).value 0) ends.val := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ends.property
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (interpolatedValuation valuation positive).value 0 x =
        interpolate cells (valuation.value 0) x - interpolate cells (valuation.value 0) 0 :=
    fun x hx0 hx1 => interpolatedValuation_value valuation positive (le_refl (0 : ℝ)) hx0 hx1
  have k1 := key ends.val.1 h0 (h1.trans (h2.trans (h3.trans h4)))
  have k2 := key ends.val.2.1 (h0.trans h1) (h2.trans (h3.trans h4))
  have k3 := key ends.val.2.2.1 (h0.trans (h1.trans h2)) (h3.trans h4)
  have k4 := key ends.val.2.2.2 (h0.trans (h1.trans (h2.trans h3))) h4
  rw [endpointScore, endpointScore, Fin.sum_univ_two, Fin.sum_univ_two]
  change (interpolate cells (valuation.value 0) ends.val.2.1 -
        interpolate cells (valuation.value 0) ends.val.1) +
      (interpolate cells (valuation.value 0) ends.val.2.2.2 -
        interpolate cells (valuation.value 0) ends.val.2.2.1) =
    ((interpolatedValuation valuation positive).value 0 ends.val.2.1 -
        (interpolatedValuation valuation positive).value 0 ends.val.1) +
      ((interpolatedValuation valuation positive).value 0 ends.val.2.2.2 -
        (interpolatedValuation valuation positive).value 0 ends.val.2.2.1)
  rw [k1, k2, k3, k4]
  ring

theorem endpointScore_id_eq_length (ends : Endpoints) :
    endpointScore (fun x : ℝ => x) ends = endpointLength ends := by
  rw [endpointScore, Fin.sum_univ_two]
  change (ends.2.1 - ends.1) + (ends.2.2.2 - ends.2.2.1) = endpointLength ends
  rfl

/-- Labeled grid plans with grid endpoints exist for every valuation, with the same
construction as `exists_labeled_grid_plan` but with `IsGridPlan` recorded. -/
theorem exists_grid_contract {n : ℕ} (positive : 0 < n) (valuation : Valuation)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ slots ≤ 2 * n, ∃ (label : Fin slots → Fin n)
      (plan : GridPlan (Fin (slots + 1)) (Fin ⌈8 / epsilon⌉₊)) (commonValue : ℝ),
      IsGridPlan plan ∧ LabeledGridContract label plan valuation epsilon commonValue := by
  let cells := ⌈8 / epsilon⌉₊
  have hlarge : (8 : ℝ) / epsilon ≤ (cells : ℝ) := Nat.le_ceil _
  have hc : 0 < cells := by
    exact_mod_cast ((show (0 : ℝ) < 8 / epsilon by positivity).trans_le hlarge)
  obtain ⟨commonValue, pieces, hp, hvalue⟩ :=
    exists_exact_physical_pieces positive (interpolatedValuation valuation hc)
  obtain ⟨slots, hslots, label, cuts, hmono, hstart, hfinish, htwo, hscores⟩ :=
    exists_labeled_slots positive pieces hp
  refine ⟨slots, hslots, label, uniformPlan hc valuation cuts, commonValue,
    uniformPlan_isGridPlan hc valuation cuts, ?_⟩
  refine ⟨uniformPlan_valid hc valuation cuts hmono.monotone hstart hfinish, ?_, hstart, hfinish,
    ?_, ?_, ?_, htwo, ?_, ?_⟩
  · intro cell
    exact grid_width_le cell.val hepsilon
  · simp [uniformPlan]
  · simp [uniformPlan]
  · change (Finset.Ioo (0 : Fin (slots + 1)) (Fin.last slots)).card ≤ slots - 1
    rw [Fin.card_Ioo]
    simp
  · intro agent
    have hlen : endpointLength (pieces agent).val.val = 1 / (n : ℝ) := by
      have h : endpointLength (pieces agent).val.val = ((1 : ℕ) : ℝ) / (n : ℝ) :=
        (pieces agent).property
      rw [h, Nat.cast_one]
    have hs : (∑ slot ∈ ownedSlots label agent,
        ((cuts slot.succ : ℝ) - (cuts slot.castSucc : ℝ))) =
          endpointScore (fun x : ℝ => x) (pieces agent).val.val :=
      hscores (fun x : ℝ => x) agent
    show (∑ slot ∈ ownedSlots label agent,
        ((cuts slot.succ : ℝ) - (cuts slot.castSucc : ℝ))) = 1 / (n : ℝ)
    rw [hs, endpointScore_id_eq_length, hlen]
  · intro agent
    show (∑ slot ∈ ownedSlots label agent,
        (interpolate cells (valuation.value 0) (cuts slot.succ : ℝ) -
          interpolate cells (valuation.value 0) (cuts slot.castSucc : ℝ))) = commonValue
    rw [hscores (interpolate cells (valuation.value 0)) agent,
      endpointScore_grid_shift valuation hc (pieces agent).val,
      endpointScore_value_zero (interpolatedValuation valuation hc) (pieces agent).val,
      hvalue agent]

/-- Labeled grid data for `cells` cells: the number of slots and the labels, the grid
plan, and the common value. It is a function of the grid values only. -/
structure GridData (n cells : ℕ) where
  slots : ℕ
  label : Fin slots → Fin n
  plan : GridPlan (Fin (slots + 1)) (Fin cells)
  commonValue : ℝ

namespace GridData

/-- The datum is a valid labeled contract for `valuation` within the `2n` slot budget. -/
abbrev Holds {n cells : ℕ} (D : GridData n cells) (epsilon : ℝ) (valuation : Valuation) : Prop :=
  D.slots ≤ 2 * n ∧ IsGridPlan D.plan ∧
    LabeledGridContract D.label D.plan valuation epsilon D.commonValue

end GridData

/-- The grid values `v([0, k/cells])` of a valuation: the only data a grid protocol reads. -/
noncomputable def gridVec (cells : ℕ) (valuation : Valuation) : Fin (cells + 1) → ℝ :=
  fun k => valuation.value 0 (grid cells k)

/-- A default datum with no slots, used only to witness nonemptiness. -/
noncomputable def defaultGridPlan {cells : ℕ} (positive : 0 < cells) :
    GridPlan (Fin (0 + 1)) (Fin cells) where
  original := fun _ => cakeStart
  cell := fun _ => ⟨0, positive⟩
  lower := fun cell => gridPoint cells cell.val positive cell.isLt.le
  upper := fun cell => gridPoint cells (cell.val + 1) positive cell.isLt
  interpolated := fun _ => 0
  internal := ∅

/-- For identical valuations the plan depends only on the grid vector: one function `Φ`
of the grid values produces, for every valuation `v`, a datum that holds for `v`. -/
theorem exists_uniform_grid_plan {n : ℕ} (positive : 0 < n) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ Φ : (Fin (⌈8 / epsilon⌉₊ + 1) → ℝ) → GridData n ⌈8 / epsilon⌉₊,
      ∀ valuation : Valuation,
        (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).Holds epsilon valuation := by
  classical
  let cells := ⌈8 / epsilon⌉₊
  have hlarge : (8 : ℝ) / epsilon ≤ (cells : ℝ) := Nat.le_ceil _
  have hc : 0 < cells := by
    exact_mod_cast ((show (0 : ℝ) < 8 / epsilon by positivity).trans_le hlarge)
  have : Nonempty (GridData n cells) := ⟨⟨0, fun i => i.elim0, defaultGridPlan hc, 0⟩⟩
  have exists_data : ∀ valuation : Valuation, ∃ D : GridData n cells,
      ∀ w : Valuation, gridVec cells w = gridVec cells valuation → D.Holds epsilon w := by
    intro valuation
    obtain ⟨slots, hslots, label, plan, commonValue, hgrid, hcontract⟩ :=
      exists_grid_contract positive valuation hepsilon
    refine ⟨⟨slots, label, plan, commonValue⟩, fun w hw => ⟨hslots, hgrid, ?_⟩⟩
    exact labeledGridContract_of_grid_agree hgrid
      (fun k hk => (congrFun hw ⟨k, Nat.lt_succ_of_le hk⟩).symm) hcontract
  refine ⟨fun G => Classical.epsilon
    (fun D : GridData n cells => ∀ w : Valuation, gridVec cells w = G → D.Holds epsilon w), ?_⟩
  intro valuation
  exact Classical.epsilon_spec (exists_data valuation) valuation rfl


end BalancedFairDivision.Addendum.CakeRWUniformPlan
