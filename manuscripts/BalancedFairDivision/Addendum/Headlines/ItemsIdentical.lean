import BalancedFairDivision.Addendum.IdenticalItemsHeadlineProof

/-! Contract: `thm:items-identical`. For every number n of agents, every ordered
set of m items, and every common valuation v : 2^M → ℝ, there is a balanced
2-connected EF[1,1] allocation. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum

theorem items_identical (n m : ℕ) (hn : 0 < n) (v : Finset (Fin m) → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected 2 A ∧
      IsEF11 (fun _ => v) A := by
  obtain ⟨A, hBalanced, hConnected, hFair⟩ :=
    IdenticalItemsHeadlineProof.restrictedWitnessFeasible_common hn v
  exact ⟨A, hBalanced, hConnected, hFair.isEFkk⟩

end FairDivision.BF.Headlines
