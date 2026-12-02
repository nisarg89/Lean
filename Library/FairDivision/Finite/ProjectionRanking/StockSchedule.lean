import FairDivision.Finite.ProjectionRanking.Model
import FairDivision.Topology.OrderedIntervalPacking.FixedMinimum

/-! The half-window parent schedule and its terminal exchange. -/

set_option autoImplicit false

namespace FairDivision.Finite.ProjectionRanking.StockSchedule

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Topology.OrderedIntervalPacking.FixedMinimum

theorem stock_schedule {m i : ℕ} (hi : i ≤ m / 2) :
    (movingStock m i).card = m - m / 2 ∧ (otherStock m i).card = m / 2 ∧
    BandIntervals (movingStock m i) ∧ BandIntervals (otherStock m i) := by
  have hle : m / 2 ≤ m := Nat.div_le_self _ _
  have count : (movingStock m i).card = m - m / 2 := by
    rw [movingStock, card_boundedInterval (by omega) (by omega)]
    omega
  have otherCount : (otherStock m i).card = m / 2 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (movingStock m i))
    rw [Finset.card_univ, Fintype.card_fin, count] at h
    unfold otherStock
    omega
  refine ⟨count, otherCount, ⟨i, m / 2, m / 2, i + (m - m / 2), le_rfl, le_rfl, ?_⟩,
    ⟨0, i, i + (m - m / 2), m, hi, by omega, ?_⟩⟩
  · ext j
    simp only [movingStock, itemInterval, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  · ext j
    simp only [otherStock, movingStock, itemInterval, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have jbound := j.isLt
    omega

theorem even_stocks_exchange {m : ℕ} (hm : m % 2 = 0) :
    movingStock m (m / 2) = otherStock m 0 ∧ otherStock m (m / 2) = movingStock m 0 := by
  constructor <;> ext j
  all_goals
    simp only [movingStock, otherStock, itemInterval, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have jbound := j.isLt
    omega

theorem odd_stocks_exchange {m : ℕ} (hm : m % 2 = 1) :
    ∃ pivot : Fin m, pivot.val = m / 2 ∧
      movingStock m (m / 2) \ {pivot} = otherStock m 0 ∧
      insert pivot (otherStock m (m / 2)) = movingStock m 0 := by
  let pivot : Fin m := ⟨m / 2, by omega⟩
  refine ⟨pivot, rfl, ?_, ?_⟩
  · ext j
    simp only [movingStock, otherStock, itemInterval, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, pivot]
    have jbound := j.isLt
    omega
  · ext j
    simp only [movingStock, otherStock, itemInterval, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, pivot]
    have jbound := j.isLt
    omega


end FairDivision.Finite.ProjectionRanking.StockSchedule
