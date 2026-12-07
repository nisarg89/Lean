import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryItemDivergence
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryParameters

/-!
# Manuscript H/K numerical boundary margin

The exact `n-1` incoming-edge count makes the paper's parameter choices
sufficient with `H=2(r+2)V` and `K=2(r+1)V`.

-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The paper's `5γ/(8n)` budget implies the shifted H/K flow margin.
The score error is at most half the finite slack. -/
theorem membership_item_shifted_boundary_margin
    (n D : ℕ) (H K CΦ ε : ℚ)
    (hn : 0 < n) (hD : 0 < D)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hprefix : ε * CΦ ≤
      membershipDelta n D (membershipRho n H K) / 2) :
    ((n - 1 : ℕ) : ℚ) *
        (ε * CΦ + membershipRho n H K * K) +
      4 * membershipDelta n D (membershipRho n H K) <
    membershipGamma *
        (1 / (n : ℚ) - membershipRho n H K) -
      membershipRho n H K * H := by
  let N : ℚ := n
  let ρ : ℚ := membershipRho n H K
  let δ : ℚ := membershipDelta n D ρ
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hnm : ((n - 1 : ℕ) : ℚ) = N - 1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hnmnon : 0 ≤ N - 1 := by
    rw [← hnm]
    exact Nat.cast_nonneg _
  have hδnon : 0 ≤ δ := by
    dsimp [δ]
    exact (membershipDelta_pos n D ρ hn hD
      (membershipRho_pos n H K hn hH hK)).le
  have hsmall : ε * CΦ ≤ δ := by
    have h : ε * CΦ ≤ δ / 2 := by
      simpa [δ, ρ] using hprefix
    linarith
  have hcorrection : 0 ≤ (N - 1) * (δ - ε * CΦ) :=
    mul_nonneg hnmnon (sub_nonneg.mpr hsmall)
  have hpaper := membership_boundary_margin n D H K hn hH hK
  have hγ : 0 < membershipGamma := membershipGamma_pos
  have hpositive : 0 < 5 * membershipGamma / (8 * N) := by
    positivity
  have hidentity :
      (membershipGamma * (1 / N - ρ) - ρ * H) -
        ((N - 1) * (ε * CΦ + ρ * K) + 4 * δ) =
      (membershipGamma / N -
        ρ * (membershipGamma + H + (N - 1) * K) -
        (N + 3) * δ) +
        (N - 1) * (δ - ε * CΦ) := by
    ring
  rw [hnm]
  change (N - 1) * (ε * CΦ + ρ * K) + 4 * δ <
    membershipGamma * (1 / N - ρ) - ρ * H
  have hpaper' : 5 * membershipGamma / (8 * N) ≤
      membershipGamma / N -
        ρ * (membershipGamma + H + (N - 1) * K) -
        (N + 3) * δ := by
    simpa [N, ρ, δ, hnm] using hpaper
  rw [← sub_pos]
  rw [hidentity]
  linarith

end FairDivision.FE
