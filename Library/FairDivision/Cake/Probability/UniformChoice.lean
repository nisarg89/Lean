import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Sort

/-!
# Finite choices from uniform ranks

Bins are half-open except that rank one is assigned to the last bin.
The pool is enumerated in increasing label order, and the history used for
independence includes whether the batch is executed.
-/

set_option autoImplicit false
noncomputable section

namespace FairDivision.Cake.UniformChoice

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

def bin (n : ℕ) (hn : 0 < n) (r : I) : Fin n :=
  if h : r = 1 then ⟨n - 1, Nat.sub_lt hn (by decide)⟩
  else ⟨⌊(n : ℝ) * (r : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) r.2.1)).2 <| by
    have hlt : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 (fun e => h (Subtype.ext e))
    simpa using mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < n by exact_mod_cast hn)⟩

theorem bin_one (n : ℕ) (hn : 0 < n) : (bin n hn 1).val = n - 1 := by
  simp [bin]

private def edge (n : ℕ) (hn : 0 < n) (j : ℕ) (hj : j ≤ n) : I :=
  ⟨(j : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn)).2 (by
      rw [one_mul]
      exact_mod_cast hj)⟩

private def endpoint {n : ℕ} (j : Fin n) : Set I :=
  if j.val = n - 1 then {1} else ∅

private theorem bin_fiber (n : ℕ) (hn : 0 < n) (j : Fin n) :
    bin n hn ⁻¹' {j} =
      Ico (edge n hn j.val j.isLt.le) (edge n hn (j.val + 1) j.isLt) ∪ endpoint j := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  ext r
  by_cases hr : r = 1
  · subst r
    have hout : (1 : I) ∉ Ico (edge n hn j.val j.isLt.le) (edge n hn (j.val+1) j.isLt) :=
      fun h => (not_lt_of_ge unitInterval.le_one') h.2
    simp only [mem_preimage, mem_singleton_iff, mem_union, hout, false_or, Fin.ext_iff, bin_one]
    by_cases hj : j.val = n - 1 <;> simp [endpoint, hj, eq_comm]
  · have hout : r ∉ endpoint j := by
      by_cases hj : j.val = n - 1 <;> simp [endpoint, hj, hr]
    simp only [mem_preimage, mem_singleton_iff, mem_union, hout, or_false, bin, dite_eq_right hr,
      Fin.ext_iff, mem_Ico]
    rw [Nat.floor_eq_iff (mul_nonneg hnR.le r.2.1)]
    change ((j.val : ℝ) ≤ (n : ℝ) * (r : ℝ) ∧ (n : ℝ) * (r : ℝ) < (j.val : ℝ) + 1) ↔
      (j.val : ℝ) / n ≤ (r : ℝ) ∧ (r : ℝ) < ((j.val + 1 : ℕ) : ℝ) / n
    rw [div_le_iff₀ hnR, lt_div_iff₀ hnR, Nat.cast_add, Nat.cast_one]
    rw [mul_comm (r : ℝ) (n : ℝ)]

theorem measurable_bin (n : ℕ) (hn : 0 < n) : Measurable (bin n hn) := by
  apply measurable_to_countable'
  intro j
  rw [bin_fiber]
  apply measurableSet_Ico.union
  by_cases hj : j.val = n - 1 <;> simp [endpoint, hj]

theorem volume_bin (n : ℕ) (hn : 0 < n) (j : Fin n) :
    (volume : Measure I) (bin n hn ⁻¹' {j}) = (n : ℝ≥0∞)⁻¹ := by
  rw [bin_fiber]
  have hnull : (volume : Measure I) (endpoint j) = 0 := by
    by_cases hj : j.val = n - 1 <;> simp [endpoint, hj]
  let s := Ico (edge n hn j.val j.isLt.le) (edge n hn (j.val + 1) j.isLt)
  change (volume : Measure I) (s ∪ endpoint j) = _
  have hu : (volume : Measure I) (s ∪ endpoint j) = volume s :=
    le_antisymm (by simpa only [hnull, add_zero] using measure_union_le (μ := volume) s (endpoint j))
      (measure_mono subset_union_left)
  rw [hu, unitInterval.volume_Ico]
  change ENNReal.ofReal (((j.val + 1 : ℕ) : ℝ) / n - (j.val : ℝ) / n) = _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div,
    ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast]

def draw {α : Type*} [LinearOrder α] (pool : Finset α) (hp : pool.Nonempty) (r : I) : α :=
  pool.orderEmbOfFin rfl (bin pool.card (Finset.card_pos.mpr hp) r)

theorem draw_mem {α : Type*} [LinearOrder α] (pool : Finset α) (hp : pool.Nonempty) (r : I) :
    draw pool hp r ∈ pool :=
  pool.orderEmbOfFin_mem rfl _

theorem measurable_draw {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (pool : Finset α) (hp : pool.Nonempty) : Measurable (draw pool hp) :=
  (measurable_of_countable (pool.orderEmbOfFin rfl)).comp (measurable_bin _ _)

theorem draw_law {α : Type*} [LinearOrder α] [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (pool : Finset α) (hp : pool.Nonempty) :
    (volume : Measure I).map (draw pool hp) = Measure.uniformOfFinset pool := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_draw pool hp) (measurableSet_singleton a),
    Measure.uniformOfFinset_apply_singleton]
  by_cases ha : a ∈ pool
  · let j := (pool.orderIsoOfFin rfl).symm ⟨a, ha⟩
    have hj : pool.orderEmbOfFin rfl j = a :=
      congrArg Subtype.val ((pool.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)
    have he : draw pool hp ⁻¹' {a} = bin pool.card (Finset.card_pos.mpr hp) ⁻¹' {j} := by
      ext r
      simp only [mem_preimage, mem_singleton_iff, draw]
      rw [← hj]
      exact (pool.orderEmbOfFin rfl).injective.eq_iff
    rw [he, volume_bin, ite_eq_left ha]
  · have he : draw pool hp ⁻¹' {a} = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro r hr
      exact ha ((mem_singleton_iff.1 hr) ▸ draw_mem pool hp r)
    rw [he, measure_empty, ite_eq_right ha]

def executedHistory {Ω β : Type*} (start : Set Ω) (history : Ω → β) (ω : Ω) : Bool × β := by
  classical
  exact (if ω ∈ start then true else false, history ω)

/-- No division by the fiber's mass is needed, so null histories are included. -/
theorem executed_fiber_draw {Ω β α : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSingletonClass β] [LinearOrder α] [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) (start : Set Ω) (history : Ω → β)
    (a : β) (pool : Finset α) (hp : pool.Nonempty) (rank : Ω → I) (picked : Ω → α)
    (hr : Measurable rank) (hlaw : μ.map rank = volume)
    (hind : (executedHistory start history) ⟂ᵢ[μ] rank)
    (hselect : ∀ ω ∈ start, history ω = a → picked ω = draw pool hp (rank ω))
    (s : Set α) (hs : MeasurableSet s) :
    μ ((start ∩ {ω | history ω = a}) ∩ picked ⁻¹' s) =
      Measure.uniformOfFinset pool s * μ (start ∩ {ω | history ω = a}) := by
  let t := draw pool hp ⁻¹' s
  have ht : MeasurableSet t := measurable_draw pool hp hs
  have he : executedHistory start history ⁻¹' {(true, a)} = start ∩ {ω | history ω = a} := by
    classical
    ext ω
    by_cases hω : ω ∈ start <;> simp [executedHistory, hω]
  have hsub : (start ∩ {ω | history ω = a}) ∩ picked ⁻¹' s =
      ((executedHistory start history) ⁻¹' {(true, a)}) ∩ rank ⁻¹' t := by
    rw [he]
    ext ω
    constructor
    · rintro ⟨⟨hw, ha⟩, hmem⟩
      exact ⟨⟨hw, ha⟩, show draw pool hp (rank ω) ∈ s from hselect ω hw ha ▸ hmem⟩
    · rintro ⟨⟨hw, ha⟩, hmem⟩
      exact ⟨⟨hw, ha⟩, show picked ω ∈ s from (hselect ω hw ha).symm ▸ hmem⟩
  rw [hsub, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) ht,
    he, ← Measure.map_apply hr ht, hlaw]
  change μ (start ∩ {ω | history ω = a}) * (volume : Measure I) (draw pool hp ⁻¹' s) = _
  rw [← Measure.map_apply (measurable_draw pool hp) hs, draw_law, mul_comm]

end FairDivision.Cake.UniformChoice
