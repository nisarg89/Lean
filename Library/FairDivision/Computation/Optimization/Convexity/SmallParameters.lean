import FairDivision.Computation.Optimization.Convexity.BoundaryPositive

/-!
# Small positive parameters for the KKM boundary margin

The outgoing-flow lower bound is positive at `rho = eps = 0`. An explicit
small common choice of both parameters satisfies the strict numerical
margin, and keeps all welfare weights positive.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Positive baseline and score-perturbation parameters can be chosen to
satisfy the boundary-flow margin for any positive fairness tolerance. -/
theorem exists_small_parameters
    (n : ℕ) (hn : 0 < n)
    (gamma V C : ℝ) (hgamma : 0 < gamma)
    (hV : 0 ≤ V) (hC : 0 ≤ C) :
    ∃ rho eps : ℝ, 0 < rho ∧ 0 < eps ∧
      (n : ℝ) * rho < 1 ∧
      (n : ℝ) * (eps * C + 2 * rho * V) <
        gamma * (1 / (n : ℝ) - rho) - 4 * rho * V := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let K : ℝ := gamma + (n : ℝ) * C +
    (2 * (n : ℝ) + 4) * V + 1
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  let t : ℝ := gamma / (4 * (n : ℝ) * K)
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have hterm : (n : ℝ) * C + 2 * (n : ℝ) * V +
      gamma + 4 * V < K := by
    dsimp [K]
    ring_nf
    linarith
  have htK : t * K = gamma / (4 * (n : ℝ)) := by
    dsimp [t]
    field_simp [ne_of_gt hnR, ne_of_gt hKpos]
  have hquarter : gamma / (4 * (n : ℝ)) < gamma / (n : ℝ) := by
    have hgn : 0 < gamma / (n : ℝ) := div_pos hgamma hnR
    have heq : gamma / (4 * (n : ℝ)) =
        (gamma / (n : ℝ)) / 4 := by ring
    rw [heq]
    linarith
  have hn_t : (n : ℝ) * t < 1 := by
    have hKgamma : gamma < K := by
      dsimp [K]
      have hnc : 0 ≤ (n : ℝ) * C := mul_nonneg hnR.le hC
      have hnv : 0 ≤ (2 * (n : ℝ) + 4) * V := by positivity
      linarith
    have heq : (n : ℝ) * t = gamma / (4 * K) := by
      dsimp [t]
      field_simp [ne_of_gt hnR, ne_of_gt hKpos]
    rw [heq]
    apply (div_lt_iff₀ (by positivity : 0 < 4 * K)).2
    linarith
  refine ⟨t, t, htpos, htpos, hn_t, ?_⟩
  have hprod := mul_lt_mul_of_pos_left hterm htpos
  have hlt : t * ((n : ℝ) * C + 2 * (n : ℝ) * V +
      gamma + 4 * V) < gamma / (n : ℝ) :=
    hprod.trans (htK.symm ▸ hquarter)
  have heq : gamma * (1 / (n : ℝ) - t) =
      gamma / (n : ℝ) - gamma * t := by ring
  rw [heq]
  nlinarith [hlt]

end FairDivision.Optimization
