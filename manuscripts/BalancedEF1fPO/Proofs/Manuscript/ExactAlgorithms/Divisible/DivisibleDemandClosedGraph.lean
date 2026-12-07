import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleBudgetMaximum

/-!
# Closed graph of utility-maximizing budget demand

Berge continuity identifies the demand graph as the intersection of the
closed budget-feasibility graph with an equality of continuous attained and
realized utility values.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The utility-demand correspondence has a closed graph. -/
theorem divisibleBudgetDemand_closedGraph
    (m : ℕ) (q budget : ℝ) (hq : 0 ≤ q) (hbudget : 0 < budget)
    (v : Fin m → ℝ) :
    IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ divisibleBudgetDemand m q budget v t.1} := by
  have hfeasible : IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ divisibleBudgetRow m q budget t.1} :=
    divisibleBudgetRow_closedGraph m q budget
  have hvalue : Continuous (fun t : (Fin m → ℝ) × (Fin m → ℝ) =>
      Econlib.Optimization.valueFunction (divisibleBundleUtility v)
        (divisibleBudgetRow m q budget t.1)) :=
    (divisibleBudgetValue_continuous m q budget hq hbudget v).comp continuous_fst
  have hrealized : Continuous (fun t : (Fin m → ℝ) × (Fin m → ℝ) =>
      divisibleBundleUtility v t.2) :=
    (divisibleBundleUtility_continuous v).comp continuous_snd
  have hequal : IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      divisibleBundleUtility v t.2 =
        Econlib.Optimization.valueFunction (divisibleBundleUtility v)
          (divisibleBudgetRow m q budget t.1)} :=
    isClosed_eq hrealized hvalue
  have hset : {t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ divisibleBudgetDemand m q budget v t.1} =
      {t | t.2 ∈ divisibleBudgetRow m q budget t.1} ∩
      {t | divisibleBundleUtility v t.2 =
        Econlib.Optimization.valueFunction (divisibleBundleUtility v)
          (divisibleBudgetRow m q budget t.1)} := by
    ext t
    constructor
    · intro ht
      constructor
      · exact ht.1
      · exact Econlib.Optimization.valueFunction_eq_of_mem_argmax
          (divisibleBudgetRow_isCompact m q budget hq t.1)
          (divisibleBudgetRow_nonempty m q budget hq hbudget.le t.1)
          (divisibleBundleUtility_continuous v).continuousOn ht
    · rintro ⟨ht, heq⟩
      constructor
      · exact ht
      · intro w hw
        have hbound : BddAbove
            (divisibleBundleUtility v '' divisibleBudgetRow m q budget t.1) :=
          ((divisibleBudgetRow_isCompact m q budget hq t.1).image
            (divisibleBundleUtility_continuous v)).bddAbove
        have hle := le_csSup hbound ⟨w, hw, rfl⟩
        exact hle.trans_eq heq.symm
  rw [hset]
  exact hfeasible.inter hequal

end FairDivision.FE
