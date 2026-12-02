import BalancedFairDivision.Addendum.HeterogeneousTwoRestrictedWitnesses

/-! The heterogeneous two-interval EF[2,2] clause of `thm:query-upper`.
The request family and search are fixed before the valuation is supplied. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum

theorem query_upper_heterogeneous_two_unconditional :
    ∃ C : ℕ, 0 < C ∧ ∀ (n m : ℕ), 0 < n → IsPrimePowerAgentCount n →
      ∃ requests : Finset (Finset (Fin m)), requests.card ≤ C * n ^ 2 * (upperSize n m) ^ 3 ∧
        Fintype.card (Fin n × ↥requests) ≤ C * n ^ 3 * (upperSize n m) ^ 3 ∧
        ∃ solve : (Fin n → ↥requests → ℝ) → Option (Allocation n m),
          ∀ v : Fin n → Finset (Fin m) → ℝ,
            ∃ A : Allocation n m, solve (fun i B => v i B.val) = some A ∧
              IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEFkk 2 v A := by
  refine ⟨24, by decide, ?_⟩
  intro n m hn hprime
  refine ⟨restrictedQueryBundles n m, card_restrictedQueryBundles n m hn,
    card_restrictedQueryRows n m hn, searchRestrictedQueryRows 2 2, ?_⟩
  intro v
  exact queryUpper_heterogeneous_two v
    (HeterogeneousTwoRestrictedWitnesses.two_deletion_restricted_witnesses hprime v)

end FairDivision.BF.Headlines
