import BalancedFairDivision.Addendum.IdenticalItemsSmallRank

/-! Step 2 of `thm:items-identical` (TeX proof, "The graph of T is compact").
Compactness ingredients for the threshold graph over a finite ground type. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraph

open IdenticalItemsSmallRank

variable {Item : Type*} [Fintype Item]

/-- The basis polytope of any matroid on a finite ground type is compact: it is the
convex hull of the finite set of basis indicator vectors. -/
theorem basisPolytope_isCompact (matroid : Matroid Item) :
    IsCompact (basisPolytope matroid) := by
  have hfinite : (basisIndicators matroid).Finite := by
    refine Set.Finite.subset (Set.finite_range
      (fun base : Set Item => basisIndicator base)) ?_
    rintro vector ⟨base, _, rfl⟩
    exact ⟨base, rfl⟩
  exact hfinite.isCompact_convexHull ℝ


end BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraph

namespace BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraph

open IdenticalItemsThresholdFibers

/-- Integral-coordinate case of the rank-two threshold fiber: with nonnegative weights
of unit-capped size and total `2`, the feasible threshold set is nonempty. Only the
nonnegativity, capacity and total hypotheses are used, so zero and one coordinates
are allowed. -/
theorem rankTwoFiber_nonempty_of_integral {Item : Type*} [Fintype Item] [DecidableEq Item]
    (data : PairIntervals Item) (weight : Item → ℝ)
    (nonneg : ∀ item, 0 ≤ weight item) (unit : ∀ item, weight item ≤ 1)
    (total : ∑ item, weight item = 2) :
    (rankTwoFiber data weight).Nonempty :=
  rankTwoFiber_nonempty data weight nonneg unit total


end BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraph
