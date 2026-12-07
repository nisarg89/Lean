import FairDivision.Computation.Optimization.Flow.ResidualBounds
import FairDivision.Computation.Optimization.Convexity.ScoreSwapGap
import FairDivision.Computation.Optimization.Convexity.SimplexWeightBounds
import FairDivision.Computation.Optimization.Prices.FairnessFlow

/-!
# The two flow estimates at a missing simplex coordinate

An outside agent has baseline weight `rho` and a substantial outgoing
flow toward a coordinate at least `1/n`. Incoming flow is small because a
whole-bundle swap cannot gain much welfare at a score maximizer.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The uniform prefix bound is nonnegative at a nonnegative price radius. -/
theorem pricePrefixBound_nonneg (n m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    0 ≤ pricePrefixBound n m M := by
  unfold pricePrefixBound
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro t _
  positivity

/-- A missing-coordinate agent has a large outgoing flow toward any agent
whose simplex coordinate is at least `1/n`. -/
theorem outside_outgoing_flow_ge {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (hrho : 0 ≤ rho) (hgamma : 0 ≤ gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i a : Fin n)
    (hi : w.1 i = 0) (ha : (1 / (n : ℝ)) ≤ w.1 a) :
    gamma * (1 / (n : ℝ) - rho) -
      4 * rho * valueL1Bound v ≤
        fairnessFlow hn hmn v rho gamma A w i a := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hia : i ≠ a := by
    intro heq
    subst a
    rw [hi] at ha
    have : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hnR
    linarith
  have hαi : simplexWeights rho w i = rho :=
    simplexWeights_of_zero rho w i hi
  have hαa : (1 / (n : ℝ)) ≤ simplexWeights rho w a :=
    inv_le_simplexWeights hn rho hrhoUpper w a ha
  have hf := fairnessResidual_abs_le_L1 hn hmn v A i a
  have hflo := (abs_le.mp hf).1
  have hprod := mul_le_mul_of_nonneg_left hflo hrho
  have hdiff := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hαa rho) hgamma
  have hmax := le_max_left
    (simplexWeights rho w i * fairnessResidual hn hmn v A i a +
      gamma * (simplexWeights rho w a - simplexWeights rho w i)) 0
  rw [hαi] at hmax
  unfold fairnessFlow
  rw [if_neg hia]
  rw [hαi]
  calc
    gamma * (1 / (n : ℝ) - rho) -
        4 * rho * valueL1Bound v =
      rho * (-(4 * valueL1Bound v)) +
        gamma * (1 / (n : ℝ) - rho) := by ring
    _ ≤ rho * fairnessResidual hn hmn v A i a +
          gamma * (simplexWeights rho w a - rho) :=
      add_le_add hprod hdiff
    _ ≤ max (rho * fairnessResidual hn hmn v A i a +
        gamma * (simplexWeights rho w a - rho)) 0 := hmax

/-- Incoming flow to a missing-coordinate agent is bounded by the score
perturbation and the baseline-weighted value difference. -/
theorem outside_incoming_flow_le {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps : ℝ)
    (hrho : 0 ≤ rho) (hgamma : 0 ≤ gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (heps : 0 ≤ eps)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i k : Fin n)
    (hi : w.1 i = 0) (hki : k ≠ i)
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights rho w) p eps A.1) :
    fairnessFlow hn hmn v rho gamma A w k i ≤
      eps * pricePrefixBound n m M +
        2 * rho * valueL1Bound v := by
  let α := simplexWeights rho w
  let V := valueL1Bound v
  have hαi : α i = rho := simplexWeights_of_zero rho w i hi
  have hαk : rho ≤ α k :=
    rho_le_simplexWeights rho hrhoUpper w k
  have hαknon : 0 ≤ α k := le_trans hrho hαk
  have hf := fairnessResidual_le_rawEnvy hn hmn v A k i
  have hprod := mul_le_mul_of_nonneg_left hf hαknon
  have hswap := scoreMax_swap_gain_le v α p eps M heps hM hp
    A.1 hscore k i
  rw [weightedWelfare_swapBundles v α A.1 k i hki] at hswap
  have hown := abs_additiveValue_le_L1 v i (bundle A.1 i)
  have hother := abs_additiveValue_le_L1 v i (bundle A.1 k)
  have hV : 0 ≤ V := valueL1Bound_nonneg v
  have hdiff : additiveValue v i (bundle A.1 i) -
      additiveValue v i (bundle A.1 k) ≤ 2 * V := by
    have h1 := (abs_le.mp hown).2
    have h2 := (abs_le.mp hother).1
    dsimp [V] at *
    linarith
  have hgammanon : gamma * (α i - α k) ≤ 0 := by
    rw [hαi]
    have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hαk) hgamma
    nlinarith
  have hCnon : 0 ≤ pricePrefixBound n m M :=
    pricePrefixBound_nonneg n m M hM
  have hBnon : 0 ≤ eps * pricePrefixBound n m M + 2 * rho * V := by
    positivity
  have hinside : α k * fairnessResidual hn hmn v A k i +
      gamma * (α i - α k) ≤
        eps * pricePrefixBound n m M + 2 * rho * V := by
    unfold rawEnvy at hprod
    rw [hαi] at hswap
    nlinarith [mul_le_mul_of_nonneg_left hdiff hrho]
  unfold fairnessFlow
  rw [if_neg hki]
  change max (α k * fairnessResidual hn hmn v A k i +
      gamma * (α i - α k)) 0 ≤ _
  exact max_le hinside hBnon

end FairDivision.Optimization
