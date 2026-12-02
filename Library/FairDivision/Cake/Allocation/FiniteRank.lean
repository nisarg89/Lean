import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tie-aware descending ranks and real quantile positions. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.FiniteRank

open Set
open scoped BigOperators

def descending {n : ℕ} {α : Type*} [LinearOrder α] (score : Fin n → α) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => OrderDual.toDual (score i))

theorem descending_antitone {n : ℕ} {α : Type*} [LinearOrder α] (score : Fin n → α) :
    Antitone (fun r => score (descending score r)) := by
  intro i j hij
  exact Tuple.monotone_sort (fun l => OrderDual.toDual (score l)) hij

/-- The selected score has at least `r+1` weak predecessors and at most `r`
strict predecessors. There is no rank to choose in `Fin 0`. -/
theorem descending_rank_counts {n : ℕ} {α : Type*} [LinearOrder α]
    (score : Fin n → α) (r : Fin n) :
    r.val + 1 ≤ (Finset.univ.filter fun i => score (descending score r) ≤ score i).card ∧
    (Finset.univ.filter fun i => score (descending score r) < score i).card ≤ r.val := by
  let σ := descending score
  have hσ := descending_antitone score
  constructor
  · have hle : (Finset.Iic r).map σ.toEmbedding ⊆
        Finset.univ.filter (fun i => score (σ r) ≤ score i) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ (Finset.mem_Iic.mp hj)⟩
    simpa only [Finset.card_map, Fin.card_Iic] using Finset.card_le_card hle
  · have hle : Finset.univ.filter (fun i => score (σ r) < score i) ⊆
        (Finset.Iio r).map σ.toEmbedding := by
      intro i hi
      have hs := (Finset.mem_filter.mp hi).2
      refine Finset.mem_map.mpr ⟨σ.symm i, Finset.mem_Iio.mpr ?_, σ.apply_symm_apply i⟩
      by_contra! h
      exact hs.not_ge (by simpa [σ] using hσ h)
    simpa only [Finset.card_map, Fin.card_Iio] using Finset.card_le_card hle

theorem exists_quantile_position {n : ℕ} {level : ℝ} (hpos : 0 < level)
    (hlevel : level ≤ n) : ∃ r : Fin n, level ≤ (r.val : ℝ) + 1 ∧ (r.val : ℝ) < level := by
  have hceil : 0 < ⌈level⌉₊ := Nat.ceil_pos.mpr hpos
  have hn : ⌈level⌉₊ ≤ n := Nat.ceil_le.mpr hlevel
  let r : Fin n := ⟨⌈level⌉₊ - 1, by omega⟩
  have hr : r.val + 1 = ⌈level⌉₊ := by change ⌈level⌉₊ - 1 + 1 = _; omega
  refine ⟨r, ?_, Nat.lt_ceil.mp (by omega)⟩
  exact (Nat.le_ceil level).trans_eq (by exact_mod_cast hr.symm)

/-- Bound a real threshold times the number of coordinates exceeding it by the total. -/
theorem threshold_mul_le_total {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i)
    {τ q : ℝ} (hτ : 0 ≤ τ) (hq : q ≤ ((Finset.univ.filter fun i => τ ≤ f i).card : ℝ)) :
    q * τ ≤ ∑ i, f i := by
  let S := Finset.univ.filter fun i => τ ≤ f i
  calc
    _ ≤ (S.card : ℝ) * τ := mul_le_mul_of_nonneg_right hq hτ
    _ = ∑ _i ∈ S, τ := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, f i := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hf i

end FairDivision.Cake.FiniteRank
