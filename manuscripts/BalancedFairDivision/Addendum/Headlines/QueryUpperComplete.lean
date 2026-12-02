import BalancedFairDivision.Addendum.Headlines.QueryUpper
import BalancedFairDivision.Addendum.HeterogeneousTwoRestrictedWitnesses
import BalancedFairDivision.Addendum.ItemsThreeWitnessFeasibility

/-! All three nonadaptive item value-query guarantees with a common bound. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum

/-- The requests and solve function are chosen before seeing the common valuation. -/
def CommonTableGuarantee (C : ℕ) : Prop :=
  ∀ (n m : ℕ), 0 < n →
    ∃ requests : Finset (Finset (Fin m)), requests.card ≤ C * n ^ 2 * (upperSize n m) ^ 3 ∧
      ∃ solve : (↥requests → ℝ) → Option (Allocation n m),
        ∀ v : Finset (Fin m) → ℝ,
          ∃ A : Allocation n m, solve (fun B => v B.val) = some A ∧
            IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 (fun _ => v) A

/-- Each agent answers the same set of requests. The count is recorded both
per agent and for the full table. -/
def HeterogeneousTableGuarantee (C intervals k : ℕ) : Prop :=
  ∀ (n m : ℕ), 0 < n → IsPrimePowerAgentCount n →
    ∃ requests : Finset (Finset (Fin m)), requests.card ≤ C * n ^ 2 * (upperSize n m) ^ 3 ∧
      Fintype.card (Fin n × ↥requests) ≤ C * n ^ 3 * (upperSize n m) ^ 3 ∧
      ∃ solve : (Fin n → ↥requests → ℝ) → Option (Allocation n m),
        ∀ v : Fin n → Finset (Fin m) → ℝ,
          ∃ A : Allocation n m, solve (fun i B => v i B.val) = some A ∧
            IsBalanced A ∧ IsIntervalConnected intervals A ∧ IsEFkk k v A

private theorem heterogeneous_table {intervals k : ℕ}
    (feasible : ∀ {n m : ℕ}, IsPrimePowerAgentCount n → ∀ v : Fin n → Finset (Fin m) → ℝ,
      RestrictedWitnessFeasible intervals k v) :
    HeterogeneousTableGuarantee 24 intervals k := by
  intro n m hn hprime
  refine ⟨restrictedQueryBundles n m, card_restrictedQueryBundles n m hn,
    card_restrictedQueryRows n m hn, searchRestrictedQueryRows intervals k, ?_⟩
  intro v
  exact searchRestrictedQueryRows_spec v (feasible hprime v)

/-- `thm:query-upper`, with one uniform constant for all three regimes. -/
theorem query_upper_unconditional :
    CommonTableGuarantee 24 ∧ HeterogeneousTableGuarantee 24 2 2 ∧
      HeterogeneousTableGuarantee 24 3 1 := by
  refine ⟨?_, heterogeneous_table (fun hn v =>
    HeterogeneousTwoRestrictedWitnesses.two_deletion_restricted_witnesses hn v),
    heterogeneous_table (fun hn v => ItemsThreeWitnessFeasibility.three_interval_restricted_witnesses hn v)⟩
  intro n m hn
  refine ⟨restrictedQueryBundles n m, card_restrictedQueryBundles n m hn,
    searchRestrictedQueryCommon, ?_⟩
  intro v
  obtain ⟨_, A, found, balanced, connected, fair, _⟩ :=
    query_upper_identical_unconditional n m hn v
  exact ⟨A, found, balanced, connected, fair⟩

end FairDivision.BF.Headlines
