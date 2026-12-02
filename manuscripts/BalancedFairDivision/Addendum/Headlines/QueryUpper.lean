import FairDivision.Definitions
import BalancedFairDivision.Addendum.IdenticalItemsHeadlineProof

/-! Contract: `thm:query-upper`. Identical valuations, any n: the balanced
2-connected EF[1,1] allocation of `thm:items-identical` is computable with
O(n²q³) queries to the common valuation, deterministically and nonadaptively.
Heterogeneous valuations at prime-power n: the EF[2,2] (`thm:items-two`) and
3-connected EF[1,1] (`thm:items-three`) allocations are each computable with
O(n²q³) queries to each agent's valuation, deterministically and nonadaptively.

Model. The query family `restrictedQueryBundles n m` is a finite Finset fixed by
(n, m) alone, so the query list is fixed in advance. The search functions read
answers only on that family, so the output depends on the valuation solely
through its values on the family (nonadaptive and deterministic).

The common-valuation theorem uses restricted-witness feasibility from
`thm:items-identical`. `QueryUpperComplete` combines this result with the two
heterogeneous guarantees. This module also contains the underlying conditional
search guarantees given restricted-witness feasibility. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum

/-- Given restricted-witness feasibility for a common valuation and n ≥ 1,
the output of the fixed common query program is a balanced 2-connected
EF[1,1] allocation, and the query family has at most 24 n² q³ bundles (q = upperSize). -/
theorem query_upper_identical (n m : ℕ) (hn : 0 < n) (v : Finset (Fin m) → ℝ)
    (hfeas : RestrictedWitnessFeasible 2 1 (fun _ : Fin n => v)) :
    (restrictedQueryBundles n m).card ≤ 24 * n ^ 2 * (upperSize n m) ^ 3 ∧
    ∃ A : Allocation n m,
      searchRestrictedQueryCommon (n := n) (fun B => v B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 (fun _ => v) A ∧
      ∀ w : Finset (Fin m) → ℝ,
        (∀ B ∈ restrictedQueryBundles n m, v B = w B) →
        searchRestrictedQueryCommon (n := n) (fun B => w B.val) =
          searchRestrictedQueryCommon (n := n) (fun B => v B.val) := by
  obtain ⟨A, found, balanced, connected, fair, count⟩ :=
    queryUpper_common_counted hn v hfeas
  refine ⟨count, A, found, balanced, connected, fair, ?_⟩
  intro w agree
  congr 1
  funext B
  exact (agree B.val B.property).symm

/-- The common query-upper guarantee for arbitrary common valuations, with no feasibility premise. -/
theorem query_upper_identical_unconditional (n m : ℕ) (hn : 0 < n)
    (v : Finset (Fin m) → ℝ) :
    (restrictedQueryBundles n m).card ≤ 24 * n ^ 2 * (upperSize n m) ^ 3 ∧
    ∃ A : Allocation n m,
      searchRestrictedQueryCommon (n := n) (fun B => v B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 (fun _ => v) A ∧
      ∀ w : Finset (Fin m) → ℝ,
        (∀ B ∈ restrictedQueryBundles n m, v B = w B) →
        searchRestrictedQueryCommon (n := n) (fun B => w B.val) =
          searchRestrictedQueryCommon (n := n) (fun B => v B.val) :=
  query_upper_identical n m hn v (IdenticalItemsHeadlineProof.restrictedWitnessFeasible_common hn v)

/-- Given restricted-witness feasibility for the EF[2,2] two-interval and
EF[1,1] three-interval guarantees at prime-power n ≥ 1, each agent is queried
on the same fixed
family, which has at most 24 n² q³ bundles, so the per-agent query count is
O(n²q³). Summed over all n agents, the answer rows total at most 24 n³ q³. -/
theorem query_upper_heterogeneous (n m : ℕ) (hn : 0 < n) (hprime : IsPrimePowerAgentCount n)
    (valuation : Fin n → Finset (Fin m) → ℝ)
    (hfeas₂ : RestrictedWitnessFeasible 2 2 valuation)
    (hfeas₃ : RestrictedWitnessFeasible 3 1 valuation) :
    (restrictedQueryBundles n m).card ≤ 24 * n ^ 2 * (upperSize n m) ^ 3 ∧
    (∃ A : Allocation n m,
      searchRestrictedQueryRows 2 2 (fun i B => valuation i B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEFkk 2 valuation A) ∧
    (∃ A : Allocation n m,
      searchRestrictedQueryRows 3 1 (fun i B => valuation i B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 3 A ∧ IsEF11 valuation A) ∧
    Fintype.card (Fin n × ↥(restrictedQueryBundles n m)) ≤ 24 * n ^ 3 * (upperSize n m) ^ 3 := by
  obtain ⟨A₂, found₂, bal₂, con₂, fair₂, total⟩ :=
    queryUpper_rows_counted (intervals := 2) (k := 2) hn valuation hfeas₂
  obtain ⟨A₃, found₃, bal₃, con₃, fair₃⟩ :=
    queryUpper_heterogeneous_three valuation hfeas₃
  exact ⟨card_restrictedQueryBundles n m hn, ⟨A₂, found₂, bal₂, con₂, fair₂⟩,
    ⟨A₃, found₃, bal₃, con₃, fair₃⟩, total⟩

/-- The common premise is discharged when m ≤ n, by singleton allocations. -/
theorem query_upper_identical_of_items_le_agents (n m : ℕ) (hn : 0 < n) (hm : m ≤ n)
    (v : Finset (Fin m) → ℝ) :
    (restrictedQueryBundles n m).card ≤ 24 * n ^ 2 * (upperSize n m) ^ 3 ∧
    ∃ A : Allocation n m,
      searchRestrictedQueryCommon (n := n) (fun B => v B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 (fun _ => v) A := by
  have feasible : RestrictedWitnessFeasible 2 1 (fun _ : Fin n => v) :=
    restrictedWitnessFeasible_of_items_le_agents hn hm (by norm_num) (by norm_num)
      (fun _ : Fin n => v)
  obtain ⟨A, found, balanced, connected, fair, count⟩ :=
    queryUpper_common_counted hn v feasible
  exact ⟨count, A, found, balanced, connected, fair⟩

end FairDivision.BF.Headlines
