import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedScalingEF1
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedSwap

/-!
# Scaling copied swapEF fairness to the fixed integer alphabet

A common positive scale also cancels from the post-exchange bundle
comparison, including both removed and added copied items.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Goods swapEF for an arbitrary copied-item value table. -/
def CopiedGoodsSwapOn {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    replicatedValue v B i j ≤ replicatedValue v B i i ∨
    ∃ h g : Fin A × Fin Q,
      B h = i ∧ B g = j ∧
      replicatedValue v B i j - (v i g.1 - v i h.1) ≤
        (1 + ε) * (replicatedValue v B i i + (v i g.1 - v i h.1))

/-- Chores swapEF for an arbitrary copied-item cost table. -/
def CopiedChoresSwapOn {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    replicatedValue v B i i ≤ replicatedValue v B i j ∨
    ∃ h g : Fin A × Fin Q,
      B h = i ∧ B g = j ∧
      replicatedValue v B i i - (v i h.1 - v i g.1) ≤
        (1 + ε) * (replicatedValue v B i j + (v i h.1 - v i g.1))

/-- Positive scaling of copied goods preserves the swapEF premise. -/
theorem copiedGoodsSwap_of_scaled {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (ε C : ℝ) (hC : 0 < C)
    (hfair : CopiedGoodsSwapOn ε (fun i g => C * goodsShift w i g) B) :
    CopiedGoodsApproxSwap ε w B := by
  intro i j
  rcases hfair i j with hno | ⟨h, g, hh, hg, hswap⟩
  · left
    rw [replicatedValue_mul_const (goodsShift w) B i j C,
      replicatedValue_mul_const (goodsShift w) B i i C] at hno
    exact (mul_le_mul_iff_of_pos_left hC).mp hno
  · right
    refine ⟨h, g, hh, hg, ?_⟩
    rw [replicatedValue_mul_const (goodsShift w) B i j C,
      replicatedValue_mul_const (goodsShift w) B i i C] at hswap
    have hscaled :
        C * (replicatedValue (goodsShift w) B i j -
          (goodsShift w i g.1 - goodsShift w i h.1)) ≤
        (1 + ε) * (C * (replicatedValue (goodsShift w) B i i +
          (goodsShift w i g.1 - goodsShift w i h.1))) := by
      nlinarith [hswap]
    exact (scaledComparison_iff _ _ C ε hC).mp hscaled

/-- Positive scaling of copied chore costs preserves the swapEF premise. -/
theorem copiedChoresSwap_of_scaled {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (ε C : ℝ) (hC : 0 < C)
    (hfair : CopiedChoresSwapOn ε (fun i g => C * choresCost w i g) B) :
    CopiedChoresApproxSwap ε w B := by
  intro i j
  rcases hfair i j with hno | ⟨h, g, hh, hg, hswap⟩
  · left
    rw [replicatedValue_mul_const (choresCost w) B i i C,
      replicatedValue_mul_const (choresCost w) B i j C] at hno
    exact (mul_le_mul_iff_of_pos_left hC).mp hno
  · right
    refine ⟨h, g, hh, hg, ?_⟩
    rw [replicatedValue_mul_const (choresCost w) B i i C,
      replicatedValue_mul_const (choresCost w) B i j C] at hswap
    have hscaled :
        C * (replicatedValue (choresCost w) B i i -
          (choresCost w i h.1 - choresCost w i g.1)) ≤
        (1 + ε) * (C * (replicatedValue (choresCost w) B i j +
          (choresCost w i h.1 - choresCost w i g.1))) := by
      nlinarith [hswap]
    exact (scaledComparison_iff _ _ C ε hC).mp hscaled

end FairDivision.FE.Hardness
