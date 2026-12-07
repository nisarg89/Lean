import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessThreeValueExact
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisibleTransfer

/-!
# Positive scaling of the hardness fairness relations

The final instances multiply shifted values by the fixed positive integer
`C=2T` to obtain the manuscript's integer alphabet. Multiplicative
fairness comparisons are homogeneous under this common scale.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A positive common scale cancels from a multiplicative comparison. -/
theorem scaledComparison_iff (a b c ε : ℝ) (hc : 0 < c) :
    c * a ≤ (1 + ε) * (c * b) ↔ a ≤ (1 + ε) * b := by
  convert (mul_le_mul_iff_of_pos_left hc :
    c * a ≤ c * ((1 + ε) * b) ↔ a ≤ (1 + ε) * b) using 1 <;> ring

/-- Multiplicative goods envy-freeness is unchanged by scaling the
shifted positive goods values. -/
theorem goodsApproxEF_scaled_iff {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (ε c : ℝ) (hc : 0 < c) :
    (∀ i j : Fin A,
      crossValue (fun a g => c * goodsShift w a g) x i j ≤
        (1 + ε) * crossValue (fun a g => c * goodsShift w a g) x i i) ↔
      GoodsApproxEF ε w x := by
  unfold GoodsApproxEF
  constructor
  · intro h i j
    have hh := h i j
    rw [crossValue_mul_const (goodsShift w) x i j c,
      crossValue_mul_const (goodsShift w) x i i c] at hh
    exact (scaledComparison_iff _ _ c ε hc).mp hh
  · intro h i j
    rw [crossValue_mul_const (goodsShift w) x i j c,
      crossValue_mul_const (goodsShift w) x i i c]
    exact (scaledComparison_iff _ _ c ε hc).mpr (h i j)

/-- The analogous cost inequality for chores is unchanged by scaling. -/
theorem choresApproxEF_scaled_iff {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (ε c : ℝ) (hc : 0 < c) :
    (∀ i j : Fin A,
      crossValue (fun a g => c * choresCost w a g) x i i ≤
        (1 + ε) * crossValue (fun a g => c * choresCost w a g) x i j) ↔
      ChoresApproxEF ε w x := by
  unfold ChoresApproxEF
  constructor
  · intro h i j
    have hh := h i j
    rw [crossValue_mul_const (choresCost w) x i i c,
      crossValue_mul_const (choresCost w) x i j c] at hh
    exact (scaledComparison_iff _ _ c ε hc).mp hh
  · intro h i j
    rw [crossValue_mul_const (choresCost w) x i i c,
      crossValue_mul_const (choresCost w) x i j c]
    exact (scaledComparison_iff _ _ c ε hc).mpr (h i j)

end FairDivision.FE.Hardness
