import FairDivision.Computation.Optimization.Convexity.ShortLongRows

/-!
# Bounded exact duals when the item count has a remainder

A short and a long row anchor the potential spread on opposite sides of
zero. Tight assigned edges then bound every item price.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- In the nonexact case, every optimal row potential lies in `[-2V,2V]`. -/
theorem potential_abs_le_two_bound_of_remainder_pos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hrem : 0 < m % n)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) (hA : IsBalanced A)
    (hd : DualFeasible v α ξ p)
    (htight : ∀ i : Fin n, ∀ g ∈ bundle A i,
      ξ i + p g = α i * v i g)
    (hshort : ∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0)
    (hlong : ∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i)
    (V : ℝ) (hV : ∀ i g, |α i * v i g| ≤ V)
    (i : Fin n) : |ξ i| ≤ 2 * V := by
  obtain ⟨s, hs⟩ := exists_short_row hn hrem A hA
  obtain ⟨l, hl⟩ := exists_long_row hn hrem A hA
  have hsi := potential_sub_le_two_bound hn hmn v α ξ p A hA hd
    htight V hV i s
  have hli := potential_sub_le_two_bound hn hmn v α ξ p A hA hd
    htight V hV l i
  have hsignS := hshort s hs
  have hsignL := hlong l hl
  apply abs_le.mpr
  constructor <;> linarith

/-- Tight assignment then bounds each item price by `3V`. -/
theorem price_abs_le_three_bound_of_remainder_pos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hrem : 0 < m % n)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) (hA : IsBalanced A)
    (hd : DualFeasible v α ξ p)
    (htight : ∀ i : Fin n, ∀ g ∈ bundle A i,
      ξ i + p g = α i * v i g)
    (hshort : ∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0)
    (hlong : ∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i)
    (V : ℝ) (hV : ∀ i g, |α i * v i g| ≤ V)
    (g : Fin m) : |p g| ≤ 3 * V := by
  have hg : g ∈ bundle A (A g) := by simp [bundle]
  have ht := htight (A g) g hg
  have hxi := abs_le.mp
    (potential_abs_le_two_bound_of_remainder_pos hn hmn hrem v α ξ p A
      hA hd htight hshort hlong V hV (A g))
  have hvg := abs_le.mp (hV (A g) g)
  apply abs_le.mpr
  constructor <;> linarith

end FairDivision.Optimization
