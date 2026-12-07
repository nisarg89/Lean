import FairDivision.Finite.ExactFairness.SupportedTransportationImbalance

/-!
# Base case of finite row balancing

If a column-stochastic square matrix has no row above unit mass,
conservation of total mass forces every row to have unit mass.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A column-stochastic square matrix with no surplus row is already
doubly stochastic. -/
theorem rowMass_eq_one_of_no_surplus {n : ℕ}
    (K : Fin n → Fin n → ℝ) (hK : IsColumnStochastic K)
    (hno : ∀ i, rowMass K i ≤ 1) :
    ∀ i, rowMass K i = 1 := by
  have hsurplusZero : ∀ i : Fin n, rowSurplus K i = 0 := by
    intro i
    unfold rowSurplus
    rw [max_eq_right]
    linarith [hno i]
  have hshortSum : (∑ i : Fin n, rowShortfall K i) = 0 := by
    rw [← sum_rowSurplus_eq_sum_rowShortfall_of_columnStochastic K hK]
    simp [hsurplusZero]
  intro i
  have hshortZero : rowShortfall K i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => rowShortfall_nonneg K j)).1 hshortSum i
      (Finset.mem_univ i)
  have hle : rowMass K i ≤ 1 := hno i
  have hother : 1 - rowMass K i ≤ rowShortfall K i :=
    le_max_left _ _
  linarith

end FairDivision.Finite
