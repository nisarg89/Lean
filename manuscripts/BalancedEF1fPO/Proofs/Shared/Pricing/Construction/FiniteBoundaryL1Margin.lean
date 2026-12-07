import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryParameters

/-!
# Finite boundary margin with the shared L1 valuation bound

The compiled Section 3 flow estimates use `valueL1Bound`, while the
manuscript states its parameters using `H` and `K`. This lemma is the
arithmetic bridge: the manuscript's `ρ` and `δ` choices give the stronger
margin needed after shifting the outgoing flow by `4δ`, provided `H,K`
dominate the L1 form of the Section 3 estimates.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The manuscript's `H=2(r+2)V` and `K=2(r+1)V` dominate the
shared Section 3 L1 flow constants whenever every bundle is nonempty. -/
theorem membership_HK_dominates_L1
    (n r : ℕ) (V : ℚ)
    (hn : 0 < n) (hr : 0 < r) (hV : 0 ≤ V) :
    membershipGamma + (2 * (n : ℚ) + 4) * V ≤
      membershipGamma + 2 * ((r : ℚ) + 2) * V +
        ((n - 1 : ℕ) : ℚ) * (2 * ((r : ℚ) + 1) * V) := by
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
  have hnminus : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hnr : (1 : ℚ) ≤ (n : ℚ) * (r : ℚ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr hr1)]
  rw [hnminus]
  nlinarith [mul_nonneg (sub_nonneg.mpr hnr) hV]

/-- The exact parameter choices leave room for the Section 3 L1
outgoing/incoming estimates and a `4δ` shift. -/
theorem membership_L1_shifted_boundary_margin
    (n D : ℕ) (H K V CΦ ε : ℚ)
    (hn : 0 < n) (hD : 0 < D) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hV : 0 ≤ V) (hCΦ : 0 ≤ CΦ) (hε : 0 ≤ ε)
    (hdom : membershipGamma + (2 * (n : ℚ) + 4) * V ≤
      membershipGamma + H + ((n - 1 : ℕ) : ℚ) * K)
    (hprefix : ε * CΦ ≤
      membershipDelta n D (membershipRho n H K) / 2) :
    (n : ℚ) * (ε * CΦ + 2 * membershipRho n H K * V) +
      4 * membershipDelta n D (membershipRho n H K) <
    membershipGamma * (1 / (n : ℚ) - membershipRho n H K) -
      4 * membershipRho n H K * V := by
  let N : ℚ := n
  let ρ : ℚ := membershipRho n H K
  let δ : ℚ := membershipDelta n D ρ
  let C : ℚ := membershipGamma + H + ((n - 1 : ℕ) : ℚ) * K
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hγ : 0 < membershipGamma := membershipGamma_pos
  have hρ : 0 < ρ := membershipRho_pos n H K hn hH hK
  have hδ : δ ≤ membershipGamma / (8 * N * (N + 3)) := by
    simpa [δ, ρ, N] using
      membershipDelta_le_boundary_budget n D (membershipRho n H K)
  have hC : 0 < C := by
    dsimp [C]
    have hnk : (0 : ℚ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hnk hK]
  have hρC : ρ * C = membershipGamma / (4 * N) := by
    dsimp [ρ, C, N, membershipRho]
    field_simp [ne_of_gt hN, ne_of_gt hC]
  have hρdom : ρ * (membershipGamma + (2 * N + 4) * V) ≤
      membershipGamma / (4 * N) := by
    calc
      _ ≤ ρ * C :=
        mul_le_mul_of_nonneg_left (by simpa [N, C] using hdom) hρ.le
      _ = _ := hρC
  have hbudget : (N / 2 + 4) * δ ≤
      membershipGamma / (4 * N) := by
    have hN3 : 0 < 8 * N * (N + 3) := by positivity
    have hδmul : δ * (8 * N * (N + 3)) ≤ membershipGamma :=
      (le_div_iff₀ hN3).mp hδ
    have hδnonneg : 0 ≤ δ := by
      dsimp [δ, ρ]
      exact (membershipDelta_pos n D (membershipRho n H K)
        hn hD hρ).le
    have hNδ : 0 ≤ N * δ := mul_nonneg hN.le hδnonneg
    apply (le_div_iff₀ (by positivity : 0 < 4 * N)).mpr
    nlinarith [hδmul, hNδ]
  have hprefix' : ε * CΦ ≤ δ / 2 := by simpa [δ, ρ] using hprefix
  have hNprefix := mul_le_mul_of_nonneg_left hprefix' hN.le
  have hmain : N * (ε * CΦ) + (2 * N + 4) * ρ * V +
      4 * δ + membershipGamma * ρ ≤
      membershipGamma / (2 * N) := by
    calc
      _ ≤ (N / 2 + 4) * δ +
          ρ * (membershipGamma + (2 * N + 4) * V) := by
        nlinarith [hNprefix]
      _ ≤ membershipGamma / (4 * N) +
          membershipGamma / (4 * N) := add_le_add hbudget hρdom
      _ = membershipGamma / (2 * N) := by ring
  have hstrict : membershipGamma / (2 * N) <
      membershipGamma / N := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 2 * N) hN).mpr
    nlinarith [hγ, hN]
  change N * (ε * CΦ + 2 * ρ * V) + 4 * δ <
    membershipGamma * (1 / N - ρ) - 4 * ρ * V
  have hdiv : membershipGamma * (1 / N) = membershipGamma / N := by ring
  rw [mul_sub, hdiv]
  nlinarith [hmain, hstrict]

end FairDivision.FE
