import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleCheapestDemand
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleDemandClosedGraph
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSlackGlobalMaximum

/-!
# Closed graph of cheapest utility demand

A putative limit bundle that was not the cheapest utility maximizer would be
beaten by a strictly affordable tied bundle. Such a bundle maximizes utility
over the entire mass polytope, so it remains an affordable maximizer at every
nearby price. Continuity of expenditures then contradicts nearby cheapest
selection. This supplies the analytic ingredient for joint Kakutani.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Cheapest utility-maximizing demand has a closed price-bundle graph when
budget is positive. -/
theorem divisibleCheapestDemand_closedGraph
    (m : ℕ) (q budget : ℝ) (hq : 0 ≤ q) (hbudget : 0 < budget)
    (v : Fin m → ℝ) :
    IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ divisibleCheapestDemand m q budget v t.1} := by
  let G : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    {t | t.2 ∈ divisibleCheapestDemand m q budget v t.1}
  let D : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    {t | t.2 ∈ divisibleBudgetDemand m q budget v t.1}
  have hDclosed : IsClosed D :=
    divisibleBudgetDemand_closedGraph m q budget hq hbudget v
  apply isClosed_iff_nhds.mpr
  intro t hnear
  have htdemand : t.2 ∈ divisibleBudgetDemand m q budget v t.1 := by
    apply (isClosed_iff_nhds.mp hDclosed) t
    intro U hU
    obtain ⟨s, hsU, hsG⟩ := hnear U hU
    exact ⟨s, hsU, hsG.1⟩
  by_contra hnotcheap
  have hcheaper : ∃ y,
      y ∈ divisibleBudgetDemand m q budget v t.1 ∧
      divisibleBundleCost t.1 y < divisibleBundleCost t.1 t.2 := by
    by_contra hnone
    apply hnotcheap
    constructor
    · exact htdemand
    · intro y hy
      have hcostle : divisibleBundleCost t.1 t.2 ≤
          divisibleBundleCost t.1 y := by
        by_contra hnotle
        exact hnone ⟨y, hy, lt_of_not_ge hnotle⟩
      change -(divisibleBundleUtility t.1 y) ≤
        -(divisibleBundleUtility t.1 t.2)
      simpa only [neg_le_neg_iff, divisibleBundleUtility_eq_cost] using hcostle
  obtain ⟨y, hy, hycost⟩ := hcheaper
  have hslack : divisibleBundleCost t.1 y < budget :=
    hycost.trans_le htdemand.1.2
  have hglobal := divisible_slack_maximizer_global v t.1 y hy hslack
  have hcosty : Continuous (fun s : (Fin m → ℝ) × (Fin m → ℝ) =>
      divisibleBundleCost s.1 y) := by
    have h : Continuous (fun p : Fin m → ℝ => divisibleBundleCost p y) := by
      unfold divisibleBundleCost
      exact continuous_finset_sum _ (fun g _ =>
        (continuous_apply g).mul continuous_const)
    exact h.comp continuous_fst
  have hcosts : Continuous (fun s : (Fin m → ℝ) × (Fin m → ℝ) =>
      divisibleBundleCost s.1 s.2) :=
    divisibleBundleCost_joint_continuous
  let U : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    {s | divisibleBundleCost s.1 y < budget ∧
      divisibleBundleCost s.1 y < divisibleBundleCost s.1 s.2}
  have hUopen : IsOpen U :=
    (isOpen_lt hcosty continuous_const).inter (isOpen_lt hcosty hcosts)
  have htU : t ∈ U := ⟨hslack, hycost⟩
  obtain ⟨s, hsU, hsG⟩ := hnear U (hUopen.mem_nhds htU)
  have hynear : y ∈ divisibleBudgetDemand m q budget v s.1 := by
    constructor
    · exact ⟨hy.1.1, hsU.1.le⟩
    · intro w hw
      exact hglobal w hw.1
  have hcheap := hsG.2 hynear
  change -(divisibleBundleUtility s.1 y) ≤
    -(divisibleBundleUtility s.1 s.2) at hcheap
  have hcostle : divisibleBundleCost s.1 s.2 ≤ divisibleBundleCost s.1 y := by
    simpa only [divisibleBundleUtility_eq_cost, neg_le_neg_iff] using hcheap
  exact (not_lt_of_ge hcostle) hsU.2

end FairDivision.FE
