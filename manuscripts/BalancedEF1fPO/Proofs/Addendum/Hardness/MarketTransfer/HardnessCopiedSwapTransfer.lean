import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedBundle
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessAggregateFairness

/-!
# Approximate swapEF transfer after replication

The item-level exchange witnesses and exact quota imply the same
`2 ε Q + 2` pre-aggregation envy estimate as EF1. The proofs explicitly
bound the exchanged bundles using the labeled-item sums.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A goods swap witness gives the manuscript's source utility envy bound. -/
theorem copiedGoodsSwap_source_envy_bound {A Q : ℕ}
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (ε : ℝ) (hε : 0 ≤ ε) (hfair : CopiedGoodsApproxSwap ε w B)
    (i j : Fin A) :
    replicatedValue w B i j - replicatedValue w B i i ≤
      2 * ε * Q + 2 := by
  rcases hfair i j with hno | ⟨h, g, hh, hg, hswap⟩
  · rw [replicatedValue_goodsShift w B hquota i j,
      replicatedValue_goodsShift w B hquota i i] at hno
    have hQ : 0 ≤ (Q : ℝ) := Nat.cast_nonneg _
    have hprod : 0 ≤ ε * (Q : ℝ) := mul_nonneg hε hQ
    nlinarith
  · have hd : w i g.1 - w i h.1 ≤ 1 := by
      linarith [(hw i g.1).2, (hw i h.1).1]
    have hpost0 := postSwap_sourceValue_le_quota w hw B hquota i h g hh
    have hpost : replicatedValue w B i i + Q +
        (w i g.1 - w i h.1) ≤ 2 * Q := by
      linarith
    rw [replicatedValue_goodsShift w B hquota i j,
      replicatedValue_goodsShift w B hquota i i] at hswap
    have hdelta : goodsShift w i g.1 - goodsShift w i h.1 =
        w i g.1 - w i h.1 := by
      unfold goodsShift
      ring
    rw [hdelta] at hswap
    exact goodsSwap_source_envy_bound _ _ _ _ _ hε hd hpost hswap

/-- A chores swap witness gives the same source utility envy bound. -/
theorem copiedChoresSwap_source_envy_bound {A Q : ℕ}
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (ε : ℝ) (hε : 0 ≤ ε) (hfair : CopiedChoresApproxSwap ε w B)
    (i j : Fin A) :
    replicatedValue w B i j - replicatedValue w B i i ≤
      2 * ε * Q + 2 := by
  rcases hfair i j with hno | ⟨h, g, hh, hg, hswap⟩
  · rw [replicatedValue_choresCost w B hquota i i,
      replicatedValue_choresCost w B hquota i j] at hno
    have hQ : 0 ≤ (Q : ℝ) := Nat.cast_nonneg _
    have hprod : 0 ≤ ε * (Q : ℝ) := mul_nonneg hε hQ
    nlinarith
  · have hd : w i g.1 - w i h.1 ≤ 1 := by
      linarith [(hw i g.1).2, (hw i h.1).1]
    have hpost0 := postSwap_sourceValue_nonneg w hw B i j h g hg
    have hpost : 2 * Q - replicatedValue w B i j +
        (w i g.1 - w i h.1) ≤ 2 * Q := by
      linarith
    rw [replicatedValue_choresCost w B hquota i i,
      replicatedValue_choresCost w B hquota i j] at hswap
    have hdelta : choresCost w i h.1 - choresCost w i g.1 =
        w i g.1 - w i h.1 := by
      unfold choresCost
      ring
    rw [hdelta] at hswap
    exact choresSwap_source_envy_bound _ _ _ _ _ hε hd hpost hswap

/-- Copied goods swapEF yields the robust source additive-envy bound. -/
theorem additiveEF_of_copiedGoodsApproxSwap {A Q : ℕ} (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (ε : ℝ) (hε : 0 ≤ ε) (hfair : CopiedGoodsApproxSwap ε w B) :
    AdditiveEF (2 * ε + 2 / Q) w (aggregateCopies B) := by
  intro i j
  rw [aggregateCopies_crossValue w B i j,
    aggregateCopies_crossValue w B i i]
  exact divided_envy_bound _ _ _ _ (Nat.cast_pos.mpr hQ)
    (copiedGoodsSwap_source_envy_bound w hw B hquota ε hε hfair i j)

/-- Copied chores swapEF yields the same robust source bound. -/
theorem additiveEF_of_copiedChoresApproxSwap {A Q : ℕ} (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (ε : ℝ) (hε : 0 ≤ ε) (hfair : CopiedChoresApproxSwap ε w B) :
    AdditiveEF (2 * ε + 2 / Q) w (aggregateCopies B) := by
  intro i j
  rw [aggregateCopies_crossValue w B i j,
    aggregateCopies_crossValue w B i i]
  exact divided_envy_bound _ _ _ _ (Nat.cast_pos.mpr hQ)
    (copiedChoresSwap_source_envy_bound w hw B hquota ε hε hfair i j)

end FairDivision.FE.Hardness
