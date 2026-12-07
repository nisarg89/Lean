import BalancedEF1fPO.Proofs.Addendum.Hardness.MarketTransfer.HardnessBalancedTransfer
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedScalingSwap

/-!
# Integer-scaled balanced allocation transfer

An output satisfying copied fairness and ordinary PO for the integer-scaled
values yields the robust source matching allocation. The instance's exact
three-value alphabet is supplied by `HardnessThreeValueExact` and included
in `HardnessBalancedTransfer`. This remains an allocation-level statement;
PPAD source hardness and an executable reduction are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Goods: the scaled integer-valued copied output solves the robust source
market after aggregation, for either approximate EF1 or swapEF. -/
theorem balancedGoods_scaledTransfer
    {A T E D : ℕ} (hA : 0 < A) (hT : 0 < T)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hE : 12 / e ≤ (E : ℝ)) (hD : 2 / c ≤ (D : ℝ))
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w)
    (B : ReplicatedAssignment A (replicationCount A E D))
    (hPO : IsReplicatedPO
      (fun i g => ((2 * T : ℕ) : ℝ) * goodsShift w i g) B)
    (hfair : CopiedGoodsEF1On (e / 12)
        (fun i g => ((2 * T : ℕ) : ℝ) * goodsShift w i g) B ∨
      CopiedGoodsSwapOn (e / 12)
        (fun i g => ((2 * T : ℕ) : ℝ) * goodsShift w i g) B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF e w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ c / A := by
  have hscale : 0 < ((2 * T : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hPO' : IsReplicatedPO (goodsShift w) B :=
    (replicatedPO_mul_const_iff (goodsShift w) B _ hscale).mp hPO
  have hfair' : CopiedGoodsApproxEF1 (e / 12) w B ∨
      CopiedGoodsApproxSwap (e / 12) w B := by
    rcases hfair with hEF1 | hSwap
    · exact Or.inl (copiedGoodsEF1_of_scaled w B _ _ hscale hEF1)
    · exact Or.inr (copiedGoodsSwap_of_scaled w B _ _ hscale hSwap)
  exact (balancedGoods_mathematicalTransfer hA hT e c he hc hE hD
    w hgrid B hPO' hfair').2

/-- Chores: the negative integer utility table is used for PO and its
positive cost table for either approximate fairness relation. -/
theorem balancedChores_scaledTransfer
    {A T E D : ℕ} (hA : 0 < A) (hT : 0 < T)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hE : 12 / e ≤ (E : ℝ)) (hD : 2 / c ≤ (D : ℝ))
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w)
    (B : ReplicatedAssignment A (replicationCount A E D))
    (hPO : IsReplicatedPO
      (fun i g => ((2 * T : ℕ) : ℝ) * choresUtility w i g) B)
    (hfair : CopiedChoresEF1On (e / 12)
        (fun i g => ((2 * T : ℕ) : ℝ) * choresCost w i g) B ∨
      CopiedChoresSwapOn (e / 12)
        (fun i g => ((2 * T : ℕ) : ℝ) * choresCost w i g) B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF e w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ c / A := by
  have hscale : 0 < ((2 * T : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hPO' : IsReplicatedPO (choresUtility w) B :=
    (replicatedPO_mul_const_iff (choresUtility w) B _ hscale).mp hPO
  have hfair' : CopiedChoresApproxEF1 (e / 12) w B ∨
      CopiedChoresApproxSwap (e / 12) w B := by
    rcases hfair with hEF1 | hSwap
    · exact Or.inl (copiedChoresEF1_of_scaled w B _ _ hscale hEF1)
    · exact Or.inr (copiedChoresSwap_of_scaled w B _ _ hscale hSwap)
  exact (balancedChores_mathematicalTransfer hA hT e c he hc hE hD
    w hgrid B hPO' hfair').2

end FairDivision.FE.Hardness
