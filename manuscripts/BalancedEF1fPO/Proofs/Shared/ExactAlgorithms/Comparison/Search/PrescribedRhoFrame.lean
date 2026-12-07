import FairDivision.Computation.Optimization.Convexity.KKMExactCommonFrame
import FairDivision.Computation.Optimization.Convexity.FixedRhoMargin
import FairDivision.Computation.Optimization.Convexity.SmallRegularizationError

/-!
# The FE exact witness frame at a prescribed positive baseline

Section 5 of the FE manuscript needs the welfare weights to stay above a
chosen rational `rho`. The Section 3 proof already contains the compact
witness-frame argument; this module exposes the same argument with `rho`
fixed by the caller. The explicit margin below is sufficient for the KKM
boundary labels and is intentionally separate from its later arithmetic
choice in terms of input value bounds.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A sufficiently small positive score perturbation preserves any strict
boundary margin already available at zero perturbation. -/
private theorem exists_positive_eps_for_prescribed_margin
    (n : ℕ) (hn : 0 < n) (rho gamma V D : ℝ)
    (hD : 0 ≤ D)
    (hbase :
      (n : ℝ) * (2 * rho * V) <
        gamma * (1 / (n : ℝ) - rho) - 4 * rho * V) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧
      (n : ℝ) * (eps₀ * D + 2 * rho * V) <
        gamma * (1 / (n : ℝ) - rho) - 4 * rho * V := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let G : ℝ :=
    gamma * (1 / (n : ℝ) - rho) - 4 * rho * V -
      (n : ℝ) * (2 * rho * V)
  have hG : 0 < G := by dsimp [G]; linarith
  let A : ℝ := (n : ℝ) * D
  have hA : 0 ≤ A := mul_nonneg hnR.le hD
  let eps₀ : ℝ := G / (2 * (A + 1))
  have hden : 0 < 2 * (A + 1) := by linarith
  have heps : 0 < eps₀ := div_pos hG hden
  have heq : eps₀ * (A + 1) = G / 2 := by
    dsimp [eps₀]
    field_simp [ne_of_gt hden]
  refine ⟨eps₀, heps, ?_⟩
  dsimp [G, A] at heq
  nlinarith

/-- Arbitrarily small total duality gap in the compact frame while `rho`
stays fixed. -/
theorem exists_kkm_frames_at_prescribed_rho {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hbase :
      (n : ℝ) * (2 * rho * valueL1Bound v) <
        gamma * (1 / (n : ℝ) - rho) -
          4 * rho * valueL1Bound v) :
    ∀ δ : ℝ, 0 < δ →
      ∃ B : Fin n → BalancedAllocation n m,
        ∃ q : stdSimplex ℝ (Fin n) × DualPoint n m,
          q ∈ exactWitnessFrame hn hmn v rho gamma
            (dualBoxRadius v) B ∧
          witnessTotalGap v rho B q ≤ δ := by
  let M := dualBoxRadius v
  let C : ℝ := ((n + m : ℕ) : ℝ) * M ^ 2
  let D : ℝ := pricePrefixBound n m M
  have hM : 0 ≤ M := by
    dsimp [M, dualBoxRadius]
    linarith [valueL1Bound_nonneg v]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := pricePrefixBound_nonneg n m M hM
  obtain ⟨eps₀, heps₀, hmargin₀⟩ :=
    exists_positive_eps_for_prescribed_margin n hn rho gamma
      (valueL1Bound v) D hD hbase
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

/-- The original finite-family compactness limit, factored once so
sharpening the boundary estimate does not duplicate its proof. -/
theorem exists_exact_kkm_witness_frame_of_approximation {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ)
    (hApprox : ∀ δ : ℝ, 0 < δ →
      ∃ B : Fin n → BalancedAllocation n m,
        ∃ q : stdSimplex ℝ (Fin n) × DualPoint n m,
          q ∈ exactWitnessFrame hn hmn v rho gamma (dualBoxRadius v) B ∧
          witnessTotalGap v rho B q ≤ δ) :
    ∃ B : Fin n → BalancedAllocation n m,
      ∃ q : stdSimplex ℝ (Fin n) × DualPoint n m,
        q ∈ exactWitnessFrame hn hmn v rho gamma
          (dualBoxRadius v) B ∧
        ∀ a : Fin n,
          balancedDualObjective q.2.1 q.2.2 =
            weightedWelfare v (simplexWeights rho q.1)
              (integralFractional (B a).1) := by
  classical
  haveI : Fintype (BalancedAllocation n m) := Fintype.ofFinite _
  let K (B : Fin n → BalancedAllocation n m) :=
    exactWitnessFrame hn hmn v rho gamma (dualBoxRadius v) B
  let gap (B : Fin n → BalancedAllocation n m) :=
    witnessTotalGap v rho B
  have hK (B : Fin n → BalancedAllocation n m) : IsCompact (K B) :=
    exactWitnessFrame_isCompact hn hmn v rho gamma (dualBoxRadius v) B
  have hCont (B : Fin n → BalancedAllocation n m) : Continuous (gap B) :=
    witnessTotalGap_continuous v rho B
  have hNonneg (B : Fin n → BalancedAllocation n m)
      (q : stdSimplex ℝ (Fin n) × DualPoint n m)
      (hq : q ∈ K B) : 0 ≤ gap B q :=
    witnessTotalGap_nonneg hn hmn v rho gamma (dualBoxRadius v) B q hq
  obtain ⟨B, q, hq, hzero⟩ :=
    exists_zero_in_finite_compact_family K hK gap hCont hNonneg
      hApprox
  refine ⟨B, q, hq, ?_⟩
  exact (witnessTotalGap_zero_iff hn hmn v rho gamma
    (dualBoxRadius v) B q hq).mp hzero


theorem exists_exact_kkm_witness_frame_at_rho {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hbase :
      (n : ℝ) * (2 * rho * valueL1Bound v) <
        gamma * (1 / (n : ℝ) - rho) -
          4 * rho * valueL1Bound v) :
    ∃ B : Fin n → BalancedAllocation n m,
      ∃ q : stdSimplex ℝ (Fin n) × DualPoint n m,
        q ∈ exactWitnessFrame hn hmn v rho gamma
          (dualBoxRadius v) B ∧
        ∀ a : Fin n,
          balancedDualObjective q.2.1 q.2.2 =
            weightedWelfare v (simplexWeights rho q.1)
              (integralFractional (B a).1) := by
  exact exists_exact_kkm_witness_frame_of_approximation hn hmn v rho gamma
    (exists_kkm_frames_at_prescribed_rho hn hmn v rho gamma
      hrho hgamma hrhoUpper hbase)

end FairDivision.FE
