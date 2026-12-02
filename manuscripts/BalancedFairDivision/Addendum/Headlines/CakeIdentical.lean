import BalancedFairDivision.Addendum.CakeIdenticalExistence

/-! Contract: `thm:cake-identical`. For every number n ≥ 1 of agents with an
identical continuous cake valuation, there is a balanced 2-connected EF division.

Modelling (see `CakePhysicalPieces`): a valuation is a function `u` on physical
pieces (sets modulo null sets), continuous in the ordered endpoints of the
two-interval sets it is evaluated on. A division is `n` pieces `children i`,
each a two-interval piece of length `1/n`, partitioning the cake (`IsPartition`).
Balance: each piece has length `1/n`. 2-connectedness: each piece is a set of
the form `piece e` for ordered endpoints `e`, a union of at most two intervals.
EF: every agent values her own piece at least as much as any other piece; since
the valuation is identical, this is `u (children j) ≤ u (children i)` for all i, j. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open BalancedFairDivision.Addendum CakePhysicalPieces CakeFeasibilityClosed
  CakeIdenticalExistence

theorem cake_identical (n : ℕ) (hn : 0 < n) (u : Piece → ℝ)
    (hu : Continuous (fun e : {e : Endpoints // Ordered e} => u (piece e))) :
    ∃ children : Fin n → Q n 1,
      IsPartition (wholeCake hn) children ∧
      (∀ i, ∃ e : {e : Endpoints // Ordered e},
        (children i).val = piece e ∧ endpointLength e.val = (1 : ℝ) / n) ∧
      ∀ i j, u (children j).val ≤ u (children i).val := by
  obtain ⟨threshold, children, hpart, hval⟩ :=
    cake_identical_of_endpoint_continuous hn (fun q => u q.val) (hu.comp continuous_subtype_val)
  refine ⟨children, hpart, ?_, fun i j => ?_⟩
  · intro i
    obtain ⟨e, he, hpiece⟩ := (children i).property
    exact ⟨e, hpiece.symm, by simpa [fixedLength] using he⟩
  · have hi : u (children i).val = threshold := hval i
    have hj : u (children j).val = threshold := hval j
    rw [hi, hj]

end FairDivision.BF.Headlines
