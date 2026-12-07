import BalancedEF1fPO.Proofs.Addendum.Hardness.MarketTransfer.HardnessRobustSwapPromise
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessThreeValueExact
import BalancedEF1fPO.Proofs.Addendum.Hardness.Replication.HardnessReplicationParameters

/-!
# Combined mathematical transfer for balanced copied allocations

These are the allocation-level conclusions of the manuscript's Section 4
replication argument. They cover EF1 or swapEF, goods or chores, with one
explicit quadratic copy count and the exact three-level value promise.
They do not assert a PPAD reduction, scaled-instance input equivalence,
or hardness of the restricted HZ source problem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A copied goods allocation satisfying ordinary PO and either approximate
EF1 or approximate swapEF yields a robust fractional source solution. The
source's fixed grid also gives exactly three integer levels after scaling. -/
theorem balancedGoods_mathematicalTransfer
    {A T E D : ℕ} (hA : 0 < A) (hT : 0 < T)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hE : 12 / e ≤ (E : ℝ)) (hD : 2 / c ≤ (D : ℝ))
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w)
    (B : ReplicatedAssignment A (replicationCount A E D))
    (hPO : IsReplicatedPO (goodsShift w) B)
    (hfair : CopiedGoodsApproxEF1 (e / 12) w B ∨
      CopiedGoodsApproxSwap (e / 12) w B) :
    (∃ r : Fin A → Fin (2 * T + 1),
      (∀ i g : Fin A,
        ((2 * T : ℕ) : ℝ) * goodsShift w i g = ((2 * T : ℕ) : ℝ) ∨
        ((2 * T : ℕ) : ℝ) * goodsShift w i g =
          ((2 * T : ℕ) : ℝ) + ((r i).val : ℝ) ∨
        ((2 * T : ℕ) : ℝ) * goodsShift w i g =
          2 * ((2 * T : ℕ) : ℝ))) ∧
    IsMatchingFractional (aggregateCopies B) ∧
    AdditiveEF e w (aggregateCopies B) ∧
    commonGainSup w (aggregateCopies B) ≤ c / A := by
  have hQ := replicationCount_pos A E D
  have hthresholds := replicationCount_thresholds A E D e c hE hD
  have hw := threeValueGrid_unit_interval hT w hgrid
  obtain ⟨r, hr⟩ := goodsShift_exact_three_levels hT w hgrid
  refine ⟨⟨r, hr⟩, ?_⟩
  rcases hfair with hEF1 | hSwap
  · exact replicatedGoodsEF1_robustPromise hA hQ e c he hc
      hthresholds.1 hthresholds.2 w hw B hPO hEF1
  · exact replicatedGoodsSwap_robustPromise hA hQ e c he hc
      hthresholds.1 hthresholds.2 w hw B hPO hSwap

/-- The same combined mathematical transfer for copied chores. -/
theorem balancedChores_mathematicalTransfer
    {A T E D : ℕ} (hA : 0 < A) (hT : 0 < T)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hE : 12 / e ≤ (E : ℝ)) (hD : 2 / c ≤ (D : ℝ))
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w)
    (B : ReplicatedAssignment A (replicationCount A E D))
    (hPO : IsReplicatedPO (choresUtility w) B)
    (hfair : CopiedChoresApproxEF1 (e / 12) w B ∨
      CopiedChoresApproxSwap (e / 12) w B) :
    (∃ r : Fin A → Fin (2 * T + 1),
      (∀ i g : Fin A,
        ((2 * T : ℕ) : ℝ) * choresUtility w i g =
          -2 * ((2 * T : ℕ) : ℝ) ∨
        ((2 * T : ℕ) : ℝ) * choresUtility w i g =
          -2 * ((2 * T : ℕ) : ℝ) + ((r i).val : ℝ) ∨
        ((2 * T : ℕ) : ℝ) * choresUtility w i g =
          -((2 * T : ℕ) : ℝ))) ∧
    IsMatchingFractional (aggregateCopies B) ∧
    AdditiveEF e w (aggregateCopies B) ∧
    commonGainSup w (aggregateCopies B) ≤ c / A := by
  have hQ := replicationCount_pos A E D
  have hthresholds := replicationCount_thresholds A E D e c hE hD
  have hw := threeValueGrid_unit_interval hT w hgrid
  obtain ⟨r, hr⟩ := choresUtility_exact_three_levels hT w hgrid
  refine ⟨⟨r, hr⟩, ?_⟩
  rcases hfair with hEF1 | hSwap
  · exact replicatedChoresEF1_robustPromise hA hQ e c he hc
      hthresholds.1 hthresholds.2 w hw B hPO hEF1
  · exact replicatedChoresSwap_robustPromise hA hQ e c he hc
      hthresholds.1 hthresholds.2 w hw B hPO hSwap

end FairDivision.FE.Hardness
