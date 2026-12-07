import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FiniteRegularizationParameters

/-!
# Numerical boundary margin for the finite FE label

This is the exact `5γ/(8n)` arithmetic appearing in the manuscript's
PPAD-membership proof. It keeps the `H,K` residual and bundle bounds
separate from the analytic flow estimates.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The middle component of the finite slack budget. -/
theorem membershipDelta_le_boundary_budget (n D : ℕ) (ρ : ℚ) :
    membershipDelta n D ρ ≤
      membershipGamma / (8 * (n : ℚ) * (n + 3)) := by
  exact le_trans (min_le_right _ _) (min_le_left _ _)

/-- With the manuscript's baseline and slack, the missing-coordinate
outgoing-minus-incoming estimate is at least `5γ/(8n)`. -/
theorem membership_boundary_margin
    (n D : ℕ) (H K : ℚ)
    (hn : 0 < n) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    5 * membershipGamma / (8 * (n : ℚ)) ≤
      membershipGamma / (n : ℚ) -
        membershipRho n H K *
          (membershipGamma + H + ((n - 1 : ℕ) : ℚ) * K) -
        ((n : ℚ) + 3) *
          membershipDelta n D (membershipRho n H K) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  let C : ℚ := membershipGamma + H + ((n - 1 : ℕ) : ℚ) * K
  have hC : 0 < C := by
    dsimp [C]
    have hnk : (0 : ℚ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hnk hK, membershipGamma_pos]
  have hρC : membershipRho n H K * C =
      membershipGamma / (4 * (n : ℚ)) := by
    change membershipGamma / (4 * (n : ℚ) * C) * C =
      membershipGamma / (4 * (n : ℚ))
    field_simp [ne_of_gt hnq, ne_of_gt hC]
  have hδ := membershipDelta_le_boundary_budget n D
    (membershipRho n H K)
  have hn3 : (0 : ℚ) < (n : ℚ) + 3 := by positivity
  have hδn : ((n : ℚ) + 3) *
      membershipDelta n D (membershipRho n H K) ≤
      membershipGamma / (8 * (n : ℚ)) := by
    calc
      _ ≤ ((n : ℚ) + 3) *
          (membershipGamma / (8 * (n : ℚ) * ((n : ℚ) + 3))) :=
        mul_le_mul_of_nonneg_left hδ hn3.le
      _ = membershipGamma / (8 * (n : ℚ)) := by
        field_simp [ne_of_gt hnq, ne_of_gt hn3]
  dsimp [C] at hρC
  rw [show membershipRho n H K *
      (membershipGamma + H + ((n - 1 : ℕ) : ℚ) * K) =
      membershipGamma / (4 * (n : ℚ)) from hρC]
  have hγ : 0 < membershipGamma := membershipGamma_pos
  have h1 : membershipGamma / (n : ℚ) -
      membershipGamma / (4 * (n : ℚ)) -
      membershipGamma / (8 * (n : ℚ)) =
      5 * membershipGamma / (8 * (n : ℚ)) := by
    field_simp [ne_of_gt hnq]
    ring
  linarith

end FairDivision.FE
