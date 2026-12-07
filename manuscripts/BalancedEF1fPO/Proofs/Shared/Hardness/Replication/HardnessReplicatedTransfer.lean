import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessAggregateFairness
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonGain

/-!
# Mathematical transfer from an integral copied allocation

These are the outcome-preserving parts of the Section 4 reduction. The
computational PPAD reduction and the hardness of the robust source relation
are separate proof obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The actual chore utility table is the negative of the nonnegative cost
used in approximate fairness. -/
def choresUtility {A : ℕ} (w : Fin A → Fin A → ℝ) :
    Fin A → Fin A → ℝ := fun i g => w i g - 2

/-- Goods: copied exact-quota ordinary PO and approximate EF1 yield a
matching-market allocation with the manuscript's quantitative guarantees. -/
theorem replicatedGoodsEF1_transfer {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (ε : ℝ) (hε : 0 ≤ ε)
    (hPO : IsReplicatedPO (goodsShift w) B)
    (hfair : CopiedGoodsApproxEF1 ε w B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF (2 * ε + 2 / Q) w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ 2 * A / Q := by
  have hquota : IsExactCopyQuota B := hPO.1
  have hsource : IsReplicatedPO w B := by
    exact (replicatedPO_add_const_iff w B 1).mp hPO
  have hmatch := aggregateCopies_matching hQ B hquota
  refine ⟨hmatch,
    additiveEF_of_copiedGoodsApproxEF1 hQ w hw B hquota ε hε hfair, ?_⟩
  exact (commonGainSup_le_iff hA w (aggregateCopies B) hw hmatch _).2
    (replicated_integral_po_common_improvement_bound hA hQ w hw B hsource)

/-- Chores: the same reduction uses utility `w-2` for Pareto optimality and
cost `2-w` for fairness. -/
theorem replicatedChoresEF1_transfer {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (ε : ℝ) (hε : 0 ≤ ε)
    (hPO : IsReplicatedPO (choresUtility w) B)
    (hfair : CopiedChoresApproxEF1 ε w B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF (2 * ε + 2 / Q) w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ 2 * A / Q := by
  have hquota : IsExactCopyQuota B := hPO.1
  have hsource : IsReplicatedPO w B := by
    change IsReplicatedPO (fun i g => w i g + (-2)) B at hPO
    exact (replicatedPO_add_const_iff w B (-2)).mp hPO
  have hmatch := aggregateCopies_matching hQ B hquota
  refine ⟨hmatch,
    additiveEF_of_copiedChoresApproxEF1 hQ w hw B hquota ε hε hfair, ?_⟩
  exact (commonGainSup_le_iff hA w (aggregateCopies B) hw hmatch _).2
    (replicated_integral_po_common_improvement_bound hA hQ w hw B hsource)

end FairDivision.FE.Hardness
