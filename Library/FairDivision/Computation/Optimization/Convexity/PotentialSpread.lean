import ArithmeticPrograms.LinearProgramming.PrimalDualPair
import FairDivision.Finite.ProjectedAllocation

/-!
# Spread of optimal row potentials

When every agent has at least one item, tight assigned edges and dual
feasibility bound the difference between any two row potentials by twice
a uniform bound on the weighted singleton values.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A balanced bundle is nonempty when there are at least as many items
as agents. -/
theorem balanced_bundle_nonempty {n m : ℕ} (hn : 0 < n)
    (hmn : n ≤ m) (A : Allocation n m) (hA : IsBalanced A)
    (i : Fin n) : (bundle A i).Nonempty := by
  have hr : 0 < m / n := Nat.div_pos hmn hn
  have hupper : m / n ≤ upperSize n m := by
    unfold upperSize
    split_ifs <;> omega
  have hcard : 0 < (bundle A i).card := by
    rcases hA i with h | h
    · omega
    · omega
  exact Finset.card_pos.mp hcard

/-- The difference of any two optimal row potentials is bounded using
an item assigned to the first agent. -/
theorem potential_sub_le_two_bound {n m : ℕ} (hn : 0 < n)
    (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) (hA : IsBalanced A)
    (hd : DualFeasible v α ξ p)
    (htight : ∀ i : Fin n, ∀ g ∈ bundle A i,
      ξ i + p g = α i * v i g)
    (V : ℝ) (hV : ∀ i g, |α i * v i g| ≤ V)
    (i j : Fin n) : ξ i - ξ j ≤ 2 * V := by
  obtain ⟨g, hg⟩ := balanced_bundle_nonempty hn hmn A hA i
  have ht := htight i g hg
  have hf := hd j g
  have hi := (abs_le.mp (hV i g)).2
  have hj := (abs_le.mp (hV j g)).1
  linarith

/-- Every pair of optimal potentials differs by at most `2V` in
absolute value. -/
theorem potential_diff_abs_le_two_bound {n m : ℕ} (hn : 0 < n)
    (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) (hA : IsBalanced A)
    (hd : DualFeasible v α ξ p)
    (htight : ∀ i : Fin n, ∀ g ∈ bundle A i,
      ξ i + p g = α i * v i g)
    (V : ℝ) (hV : ∀ i g, |α i * v i g| ≤ V)
    (i j : Fin n) : |ξ i - ξ j| ≤ 2 * V := by
  apply abs_le.mpr
  constructor
  · have h := potential_sub_le_two_bound hn hmn v α ξ p A hA hd
      htight V hV j i
    linarith
  · exact potential_sub_le_two_bound hn hmn v α ξ p A hA hd
      htight V hV i j

end FairDivision.Optimization
