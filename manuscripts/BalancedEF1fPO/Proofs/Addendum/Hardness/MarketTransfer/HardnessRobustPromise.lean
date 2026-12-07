import BalancedEF1fPO.Proofs.Addendum.Hardness.MarketTransfer.HardnessParameterBounds

/-!
# Robust source promises recovered from copied allocations

This is the quantitative endpoint of the manuscript's mathematical
replication argument. It does not by itself assert PPAD-hardness or a
polynomial-time reduction; those computational statements require the
external restricted-HZ source and a costed construction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's parameter choice turns the intermediate copied-market
bounds into the exact additive-envy and common-improvement source promises. -/
theorem robustPromise_of_copiedBounds {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hQe : 12 / e ≤ (Q : ℝ))
    (hQc : 2 * (A : ℝ) ^ 2 / c ≤ (Q : ℝ))
    (w x : Fin A → Fin A → ℝ)
    (hfair : AdditiveEF (2 * (e / 12) + 2 / Q) w x)
    (hgain : commonGainSup w x ≤ 2 * A / Q) :
    AdditiveEF e w x ∧ commonGainSup w x ≤ c / A := by
  obtain ⟨henvy, hstrict⟩ :=
    copied_envy_parameter_bound e (e / 12) Q he hQ rfl hQe
  have hgainBound := copied_efficiency_parameter_bound A Q c hA hQ hc hQc
  constructor
  · intro i j
    exact (hfair i j).trans (le_trans henvy (le_of_lt hstrict))
  · exact hgain.trans hgainBound

/-- Copied approximate EF1 and ordinary PO for positive goods solve the
robust source conditions with the manuscript's constant choice. -/
theorem replicatedGoodsEF1_robustPromise {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hQe : 12 / e ≤ (Q : ℝ))
    (hQc : 2 * (A : ℝ) ^ 2 / c ≤ (Q : ℝ))
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q)
    (hPO : IsReplicatedPO (goodsShift w) B)
    (hfair : CopiedGoodsApproxEF1 (e / 12) w B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF e w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ c / A := by
  have htransfer := replicatedGoodsEF1_transfer hA hQ w hw B
    (e / 12) (le_of_lt (div_pos he (by norm_num))) hPO hfair
  refine ⟨htransfer.1, ?_⟩
  exact robustPromise_of_copiedBounds hA hQ e c he hc hQe hQc
    w (aggregateCopies B) htransfer.2.1 htransfer.2.2

/-- The identical robust promise follows from copied approximate chore EF1
and ordinary PO under exact quotas. -/
theorem replicatedChoresEF1_robustPromise {A Q : ℕ}
    (hA : 0 < A) (hQ : 0 < Q)
    (e c : ℝ) (he : 0 < e) (hc : 0 < c)
    (hQe : 12 / e ≤ (Q : ℝ))
    (hQc : 2 * (A : ℝ) ^ 2 / c ≤ (Q : ℝ))
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q)
    (hPO : IsReplicatedPO (choresUtility w) B)
    (hfair : CopiedChoresApproxEF1 (e / 12) w B) :
    IsMatchingFractional (aggregateCopies B) ∧
      AdditiveEF e w (aggregateCopies B) ∧
      commonGainSup w (aggregateCopies B) ≤ c / A := by
  have htransfer := replicatedChoresEF1_transfer hA hQ w hw B
    (e / 12) (le_of_lt (div_pos he (by norm_num))) hPO hfair
  refine ⟨htransfer.1, ?_⟩
  exact robustPromise_of_copiedBounds hA hQ e c he hc hQe hQc
    w (aggregateCopies B) htransfer.2.1 htransfer.2.2

end FairDivision.FE.Hardness
