import FairDivision.Computation.Optimization.Flow.BoundaryFlowBounds
import FairDivision.Computation.Optimization.Convexity.KKMFaceFromDivergence

/-!
# Positive divergence on simplex faces

A uniform outgoing-flow lower bound beats the sum of all incoming-flow
upper bounds when `rho` and the score perturbation are sufficiently small.
This proves the numerical face condition required by closed-set KKM.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A missing-coordinate agent has positive divergence under the explicit
uniform margin inequality. -/
theorem outside_divergence_positive {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps : ℝ)
    (hrho : 0 ≤ rho) (hgamma : 0 ≤ gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (heps : 0 ≤ eps)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n)
    (hi : w.1 i = 0)
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights rho w) p eps A.1)
    (hmargin :
      (n : ℝ) *
        (eps * pricePrefixBound n m M +
          2 * rho * valueL1Bound v) <
      gamma * (1 / (n : ℝ) - rho) -
        4 * rho * valueL1Bound v) :
    0 < fairnessDivergence hn hmn v rho gamma A w i := by
  obtain ⟨a, ha⟩ := exists_simplex_coordinate_ge_inv hn w
  have hout := outside_outgoing_flow_ge hn hmn v rho gamma
    hrho hgamma hrhoUpper A w i a hi ha
  have houtsum : fairnessFlow hn hmn v rho gamma A w i a ≤
      ∑ j : Fin n, fairnessFlow hn hmn v rho gamma A w i j :=
    Finset.single_le_sum
      (fun j _ => fairnessFlow_nonneg hn hmn v rho gamma A w i j)
      (Finset.mem_univ a)
  let B : ℝ := eps * pricePrefixBound n m M +
    2 * rho * valueL1Bound v
  have hBnon : 0 ≤ B := by
    dsimp [B]
    have hC := pricePrefixBound_nonneg n m M hM
    have hV := valueL1Bound_nonneg v
    positivity
  have hinsum :
      (∑ k : Fin n, fairnessFlow hn hmn v rho gamma A w k i) ≤
      (n : ℝ) * B := by
    calc
      _ ≤ ∑ _k : Fin n, B := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hki : k = i
        · subst k
          simp [fairnessFlow, B, hBnon]
        · exact outside_incoming_flow_le hn hmn v rho gamma eps
            hrho hgamma hrhoUpper heps A w i k hi hki
            p M hM hp hscore
      _ = (n : ℝ) * B := by simp
  unfold fairnessDivergence
  dsimp [B] at hinsum hBnon
  linarith

/-- The explicit margin inequality implies the KKM face condition for
continuous regularized prices. -/
theorem kkmFace_of_margin {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps : ℝ)
    (hrho : 0 ≤ rho) (hgamma : 0 ≤ gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (heps : 0 ≤ eps)
    (z : stdSimplex ℝ (Fin n) → DualPoint n m)
    (hz : ∀ w, z w ∈ dualFeasibleBox v (simplexWeights rho w)
      (dualBoxRadius v))
    (hmargin :
      (n : ℝ) *
        (eps * pricePrefixBound n m (dualBoxRadius v) +
          2 * rho * valueL1Bound v) <
      gamma * (1 / (n : ℝ) - rho) -
        4 * rho * valueL1Bound v) :
    ∀ (σ : Finset (Fin n)) (w : stdSimplex ℝ (Fin n)),
      (∀ i ∉ σ, w.1 i = 0) →
        ∃ i ∈ σ, w ∈ kkmLabelSet hn hmn v rho gamma eps z i := by
  apply kkmFace_of_outside_positive hn hmn v rho gamma eps z
  intro σ w hface A hA i hi
  have hM : 0 ≤ dualBoxRadius v := by
    unfold dualBoxRadius
    linarith [valueL1Bound_nonneg v]
  exact outside_divergence_positive hn hmn v rho gamma eps
    hrho hgamma hrhoUpper heps A w i (hface i hi)
    (z w).2 (dualBoxRadius v) hM (hz w).2.1 hA hmargin

end FairDivision.Optimization
