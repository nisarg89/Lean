import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessScalingFairness
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedEF1

/-!
# Scaling copied EF1 fairness to the fixed integer alphabet

The output problem uses values multiplied by the fixed positive integer
`C=2T`. These one-way bridges recover the unscaled copied EF1 premise
used by the mathematical replication transfer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Approximate goods EF1 for an arbitrary copied-item value table. -/
def CopiedGoodsEF1On {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    replicatedValue v B i j ≤ (1 + ε) * replicatedValue v B i i ∨
    ∃ gc : Fin A × Fin Q, B gc = j ∧
      replicatedValue v B i j - v i gc.1 ≤
        (1 + ε) * replicatedValue v B i i

/-- Approximate chores EF1 for an arbitrary copied-item cost table. -/
def CopiedChoresEF1On {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    replicatedValue v B i i ≤ replicatedValue v B i j ∨
    ∃ gc : Fin A × Fin Q, B gc = i ∧
      replicatedValue v B i i - v i gc.1 ≤
        (1 + ε) * replicatedValue v B i j

/-- Positive scaling of shifted goods preserves the copied EF1 condition
needed for source-market recovery. -/
theorem copiedGoodsEF1_of_scaled {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (ε C : ℝ) (hC : 0 < C)
    (hfair : CopiedGoodsEF1On ε (fun i g => C * goodsShift w i g) B) :
    CopiedGoodsApproxEF1 ε w B := by
  intro i j
  rcases hfair i j with hno | ⟨gc, hgc, hdel⟩
  · left
    rw [replicatedValue_mul_const (goodsShift w) B i j C,
      replicatedValue_mul_const (goodsShift w) B i i C] at hno
    exact (scaledComparison_iff _ _ C ε hC).mp hno
  · right
    refine ⟨gc, hgc, ?_⟩
    rw [replicatedValue_mul_const (goodsShift w) B i j C,
      replicatedValue_mul_const (goodsShift w) B i i C] at hdel
    have hscaled :
        C * (replicatedValue (goodsShift w) B i j - goodsShift w i gc.1) ≤
          (1 + ε) * (C * replicatedValue (goodsShift w) B i i) := by
      nlinarith [hdel]
    exact (scaledComparison_iff _ _ C ε hC).mp hscaled

/-- The analogous scaling bridge for copied chore costs. -/
theorem copiedChoresEF1_of_scaled {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (ε C : ℝ) (hC : 0 < C)
    (hfair : CopiedChoresEF1On ε (fun i g => C * choresCost w i g) B) :
    CopiedChoresApproxEF1 ε w B := by
  intro i j
  rcases hfair i j with hno | ⟨gc, hgc, hdel⟩
  · left
    rw [replicatedValue_mul_const (choresCost w) B i i C,
      replicatedValue_mul_const (choresCost w) B i j C] at hno
    exact (mul_le_mul_iff_of_pos_left hC).mp hno
  · right
    refine ⟨gc, hgc, ?_⟩
    rw [replicatedValue_mul_const (choresCost w) B i i C,
      replicatedValue_mul_const (choresCost w) B i j C] at hdel
    have hscaled :
        C * (replicatedValue (choresCost w) B i i - choresCost w i gc.1) ≤
          (1 + ε) * (C * replicatedValue (choresCost w) B i j) := by
      nlinarith [hdel]
    exact (scaledComparison_iff _ _ C ε hC).mp hscaled

end FairDivision.FE.Hardness
