import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSpendingConstant

/-!
# Numerical budget for restricted-HZ recovery

The manuscript chooses the copy count large enough that both the
source-row spending error and the best-response error fit within the
fixed source approximation. This module states the arithmetic in a
form independent of the market's combinatorial construction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's large-copy choice controls the two source-recovery
errors once the forbidden mass is at most one. -/
theorem expandedSourceRecovery_errorBudget
    (N I B K M ζ ρ θ e : ℝ)
    (hN : 0 ≤ N) (hI : 0 ≤ I)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hK : 0 < K) (hM : 1 ≤ M) (hζ : 0 < ζ)
    (hcopies : 100 * M * (2 * N + 1) * (I + 1) ≤ ζ * K)
    (hρ : ρ ≤ ζ / 100)
    (hθ : θ ≤ ζ / 100)
    (he : e ≤ ζ / 100) :
    M * (2 * N + 1) * ((I + B) / K) ≤ ζ ∧
      5 * ρ + θ + e + 2 * N * ((I + B) / K) ≤ ζ := by
  let E : ℝ := (I + B) / K
  have hE0 : 0 ≤ E := div_nonneg (by linarith) (le_of_lt hK)
  have hEupper : E ≤ (I + 1) / K := by
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hK)
  have hcoef0 : 0 ≤ M * (2 * N + 1) := by positivity
  have hbudgetStep :
      M * (2 * N + 1) * E ≤ M * (2 * N + 1) * ((I + 1) / K) :=
    mul_le_mul_of_nonneg_left hEupper hcoef0
  have hcopyBound : 100 * M * (2 * N + 1) * (I + 1) / K ≤ ζ :=
    (div_le_iff₀ hK).2 hcopies
  have hbudget100 : M * (2 * N + 1) * ((I + 1) / K) ≤ ζ / 100 := by
    have hid : M * (2 * N + 1) * ((I + 1) / K) =
        (100 * M * (2 * N + 1) * (I + 1) / K) / 100 := by ring
    rw [hid]
    exact div_le_div_of_nonneg_right hcopyBound (by norm_num)
  have hMcoef : 2 * N ≤ M * (2 * N + 1) := by
    have hnonneg : 0 ≤ (M - 1) * (2 * N + 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hutilityStep : 2 * N * E ≤ M * (2 * N + 1) * E :=
    mul_le_mul_of_nonneg_right hMcoef hE0
  constructor
  · dsimp [E] at hbudgetStep ⊢
    linarith [hbudgetStep, hbudget100]
  · dsimp [E] at hutilityStep ⊢
    linarith [hutilityStep, hbudgetStep, hbudget100, hρ, hθ, he]

end FairDivision.FE.Hardness
