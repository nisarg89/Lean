import BalancedFairDivision.Addendum.CakeGridInterpolation

/-!
# Query-count bound for the uniform Robertson–Webb protocol

The uniform protocol of `CakeRWUniformProtocol` uses at most
`(⌈8 / ε⌉₊ - 1) + (2 * n - 1)` queries. This file only states the claim that this
count is `O(n + 1/ε)`, as an explicit constant. It is not proved here.
-/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.CakeRWUniformQueryBound

/-- The query count of the uniform protocol for `n` agents and tolerance `ε`. -/
noncomputable def uniformQueryCount (n : ℕ) (ε : ℝ) : ℕ :=
  (⌈8 / ε⌉₊ - 1) + (2 * n - 1)

/-- The query count is at most `C * (n + 1/ε)` for every `n ≥ 1` and `ε > 0`. -/
def UniformQueryBigO : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (ε : ℝ), 0 < n → 0 < ε →
    (uniformQueryCount n ε : ℝ) ≤ C * ((n : ℝ) + 1 / ε)

end BalancedFairDivision.Addendum.CakeRWUniformQueryBound
