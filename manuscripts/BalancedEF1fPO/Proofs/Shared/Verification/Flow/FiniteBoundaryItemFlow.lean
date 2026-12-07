import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryItemBounds
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryFlow

/-!
# The manuscript's per-item flow estimates

These replace the coarse instance-wide L1 constants in the shared Section 3
flow estimates by `H = 2(r+2)V` and `K = 2(r+1)V`, where `V` bounds each
singleton value. The structural flow argument is otherwise identical.

-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A missing-coordinate row sends at least the manuscript's `H`-adjusted
amount toward a coordinate of weight at least `1/n`. -/
theorem outside_outgoing_flow_ge_item {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (V rho gamma : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ i g, |v i g| ≤ V)
    (hrho : 0 ≤ rho) (hgamma : 0 ≤ gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i a : Fin n)
    (hi : w.1 i = 0) (ha : (1 / (n : ℝ)) ≤ w.1 a) :
    gamma * (1 / (n : ℝ) - rho) -
      rho * (2 * (((m / n : ℕ) : ℝ) + 2) * V) ≤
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
  have hf := fairnessResidual_abs_le_H hn hmn v A i a V hV hitem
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
        rho * (2 * (((m / n : ℕ) : ℝ) + 2) * V) =
      rho * (-(2 * (((m / n : ℕ) : ℝ) + 2) * V)) +
        gamma * (1 / (n : ℝ) - rho) := by ring
    _ ≤ rho * fairnessResidual hn hmn v A i a +
          gamma * (simplexWeights rho w a - rho) :=
      add_le_add hprod hdiff
    _ ≤ max (rho * fairnessResidual hn hmn v A i a +
        gamma * (simplexWeights rho w a - rho)) 0 := hmax

/-- Each incoming flow to a missing-coordinate row is at most the score
error plus baseline weight times the manuscript's `K`. -/
theorem outside_incoming_flow_le_item {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (V rho gamma eps : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ i g, |v i g| ≤ V)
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
        rho * (2 * (((m / n : ℕ) : ℝ) + 1) * V) := by
  let α := simplexWeights rho w
  have hαi : α i = rho := simplexWeights_of_zero rho w i hi
  have hαk : rho ≤ α k := rho_le_simplexWeights rho hrhoUpper w k
  have hαknon : 0 ≤ α k := le_trans hrho hαk
  have hf := fairnessResidual_le_rawEnvy hn hmn v A k i
  have hprod := mul_le_mul_of_nonneg_left hf hαknon
  have hswap := scoreMax_swap_gain_le v α p eps M heps hM hp
    A.1 hscore k i
  rw [weightedWelfare_swapBundles v α A.1 k i hki] at hswap
  have hdiff : additiveValue v i (bundle A.1 i) -
      additiveValue v i (bundle A.1 k) ≤
      2 * (((m / n : ℕ) : ℝ) + 1) * V :=
    balancedBundleValue_sub_le_K v A i i k V hV hitem
  have hgammanon : gamma * (α i - α k) ≤ 0 := by
    rw [hαi]
    have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hαk) hgamma
    nlinarith
  have hCnon : 0 ≤ pricePrefixBound n m M :=
    pricePrefixBound_nonneg n m M hM
  have hBnon : 0 ≤ eps * pricePrefixBound n m M +
      rho * (2 * (((m / n : ℕ) : ℝ) + 1) * V) := by
    positivity
  have hinside : α k * fairnessResidual hn hmn v A k i +
      gamma * (α i - α k) ≤
        eps * pricePrefixBound n m M +
          rho * (2 * (((m / n : ℕ) : ℝ) + 1) * V) := by
    unfold rawEnvy at hprod
    rw [hαi] at hswap
    nlinarith [mul_le_mul_of_nonneg_left hdiff hrho]
  unfold fairnessFlow
  rw [if_neg hki]
  change max (α k * fairnessResidual hn hmn v A k i +
      gamma * (α i - α k)) 0 ≤ _
  exact max_le hinside hBnon

end FairDivision.FE
