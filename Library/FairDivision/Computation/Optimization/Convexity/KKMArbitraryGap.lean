import FairDivision.Computation.Optimization.Convexity.KKMFrameApproximation
import FairDivision.Computation.Optimization.Convexity.FixedRhoMargin
import FairDivision.Computation.Optimization.Convexity.SmallRegularizationError

/-!
# Arbitrarily small total gap with one fixed positive baseline

For a fixed fairness tolerance, choose the baseline weight once. Then
shrink both regularizers while preserving the KKM boundary margin.
The resulting witness tuples lie in their compact frames and have total
primal-dual gap below any prescribed positive tolerance.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_kkm_frames_with_arbitrarily_small_gap {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (gamma : ℝ) (hgamma : 0 < gamma) :
    ∃ rho : ℝ, 0 < rho ∧ (n : ℝ) * rho < 1 ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ B : Fin n → BalancedAllocation n m,
          ∃ q : stdSimplex ℝ (Fin n) × DualPoint n m,
            q ∈ exactWitnessFrame hn hmn v rho gamma
              (dualBoxRadius v) B ∧
            witnessTotalGap v rho B q ≤ δ := by
  let M := dualBoxRadius v
  let C : ℝ := ((n + m : ℕ) : ℝ) * M ^ 2
  let D : ℝ := pricePrefixBound n m M
  have hV : 0 ≤ valueL1Bound v := valueL1Bound_nonneg v
  have hM : 0 ≤ M := by
    dsimp [M, dualBoxRadius]
    linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hD : 0 ≤ D := pricePrefixBound_nonneg n m M hM
  obtain ⟨rho, eps₀, hrho, heps₀, hrhoUpper, hmargin₀⟩ :=
    exists_small_parameters n hn gamma (valueL1Bound v) D
      hgamma hV hD
  refine ⟨rho, hrho, hrhoUpper, ?_⟩
  intro δ hδ
  obtain ⟨eps, lam, heps, hepsLe, hlam, hErr⟩ :=
    exists_small_regularization_error n hn C D eps₀ δ
      hC hD heps₀ hδ
  have hmargin := boundary_margin_of_smaller_eps
    n gamma rho (valueL1Bound v) D eps eps₀ hD hepsLe hmargin₀
  obtain ⟨B, q, hframe, hgap⟩ :=
    exists_kkm_frame_approximation hn hmn v rho gamma eps lam
      hrho hgamma heps hlam hrhoUpper hmargin
  exact ⟨B, q, hframe, hgap.trans hErr⟩

end FairDivision.Optimization
