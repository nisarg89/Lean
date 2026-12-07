import BalancedEF1fPO.Proofs.Addendum.Hardness.MarketTransfer.HardnessRobustPromise
import BalancedEF1fPO.Proofs.Addendum.Hardness.Replication.HardnessReplicatedSwapTransfer

/-!
# Robust source promises recovered from copied swap allocations

These are the swapEF companions to the copied EF1 promises. They remain
mathematical transfer statements, pending the external PPAD source and a
costed reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Copied approximate goods swapEF and ordinary PO imply the manuscript's
robust source conditions with its parameter choice. -/
theorem replicatedGoodsSwap_robustPromise {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hQe : 12 / e ≤ (Q : ℝ))
    (hQc : 2 * (A : ℝ) ^ 2 / c ≤ (Q : ℝ))
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q)
    (hPO : IsReplicatedPO (goodsShift w) B)
    (hfair : CopiedGoodsApproxSwap (e / 12) w B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF e w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ c / A := by
  have htransfer := replicatedGoodsSwap_transfer hA hQ w hw B
    (e / 12) (le_of_lt (div_pos he (by norm_num))) hPO hfair
  refine ⟨htransfer.1, ?_⟩
  exact robustPromise_of_copiedBounds hA hQ e c he hc hQe hQc
    w (aggregateCopies B) htransfer.2.1 htransfer.2.2

/-- The same robust promise follows from copied approximate chore swapEF
and ordinary PO under exact quotas. -/
theorem replicatedChoresSwap_robustPromise {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hQe : 12 / e ≤ (Q : ℝ))
    (hQc : 2 * (A : ℝ) ^ 2 / c ≤ (Q : ℝ))
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q)
    (hPO : IsReplicatedPO (choresUtility w) B)
    (hfair : CopiedChoresApproxSwap (e / 12) w B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF e w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ c / A := by
  have htransfer := replicatedChoresSwap_transfer hA hQ w hw B
    (e / 12) (le_of_lt (div_pos he (by norm_num))) hPO hfair
  refine ⟨htransfer.1, ?_⟩
  exact robustPromise_of_copiedBounds hA hQ e c he hc hQe hQc
    w (aggregateCopies B) htransfer.2.1 htransfer.2.2

end FairDivision.FE.Hardness
