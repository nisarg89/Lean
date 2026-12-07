import BalancedEF1fPO.Proofs.Addendum.Hardness.MarketTransfer.HardnessCopiedSwapTransfer
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessReplicatedTransfer

/-! The manuscript's replicated swapEF outcome-preserving reductions. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A copied goods allocation that is approximately swapEF and ordinary PO
solves the quantitative robust source conditions after aggregation. -/
theorem replicatedGoodsSwap_transfer {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (ε : ℝ) (hε : 0 ≤ ε)
    (hPO : IsReplicatedPO (goodsShift w) B)
    (hfair : CopiedGoodsApproxSwap ε w B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF (2 * ε + 2 / Q) w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ 2 * A / Q := by
  have hquota : IsExactCopyQuota B := hPO.1
  have hsource : IsReplicatedPO w B :=
    (replicatedPO_add_const_iff w B 1).mp hPO
  have hmatch := aggregateCopies_matching hQ B hquota
  exact ⟨hmatch,
    additiveEF_of_copiedGoodsApproxSwap hQ w hw B hquota ε hε hfair,
    (commonGainSup_le_iff hA w (aggregateCopies B) hw hmatch _).2
      (replicated_integral_po_common_improvement_bound hA hQ w hw B hsource)⟩

/-- The analogous copied chores transfer uses the negative utility table
`w-2` for PO and the cost table `2-w` for swap fairness. -/
theorem replicatedChoresSwap_transfer {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (ε : ℝ) (hε : 0 ≤ ε)
    (hPO : IsReplicatedPO (choresUtility w) B)
    (hfair : CopiedChoresApproxSwap ε w B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF (2 * ε + 2 / Q) w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ 2 * A / Q := by
  have hquota : IsExactCopyQuota B := hPO.1
  have hsource : IsReplicatedPO w B := by
    change IsReplicatedPO (fun i g => w i g + (-2)) B at hPO
    exact (replicatedPO_add_const_iff w B (-2)).mp hPO
  have hmatch := aggregateCopies_matching hQ B hquota
  exact ⟨hmatch,
    additiveEF_of_copiedChoresApproxSwap hQ w hw B hquota ε hε hfair,
    (commonGainSup_le_iff hA w (aggregateCopies B) hw hmatch _).2
      (replicated_integral_po_common_improvement_bound hA hQ w hw B hsource)⟩

end FairDivision.FE.Hardness
