import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedEF1

/-!
# Approximate swap fairness in the copied market

The predicates below express the manuscript's exact one-for-one exchange
comparison on labeled copies. The numerical transfer is developed separately
because it also needs the fact that every exchanged bundle still has quota
`Q` and unit-bounded source utility.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Approximate swapEF for copied goods. An exchange removes `h` from the
envier and `g` from the envied agent, then evaluates both changed bundles. -/
def CopiedGoodsApproxSwap {A Q : ℕ} (ε : ℝ)
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    replicatedValue (goodsShift w) B i j ≤
        replicatedValue (goodsShift w) B i i ∨
    ∃ h g : Fin A × Fin Q,
      B h = i ∧ B g = j ∧
      replicatedValue (goodsShift w) B i j -
          (goodsShift w i g.1 - goodsShift w i h.1) ≤
        (1 + ε) * (replicatedValue (goodsShift w) B i i +
          (goodsShift w i g.1 - goodsShift w i h.1))

/-- Approximate swapEF for copied chores, formulated with nonnegative
costs. The utility improvement from the exchange is a cost decrease. -/
def CopiedChoresApproxSwap {A Q : ℕ} (ε : ℝ)
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    replicatedValue (choresCost w) B i i ≤
        replicatedValue (choresCost w) B i j ∨
    ∃ h g : Fin A × Fin Q,
      B h = i ∧ B g = j ∧
      replicatedValue (choresCost w) B i i -
          (choresCost w i h.1 - choresCost w i g.1) ≤
        (1 + ε) * (replicatedValue (choresCost w) B i j +
          (choresCost w i h.1 - choresCost w i g.1))

end FairDivision.FE.Hardness
