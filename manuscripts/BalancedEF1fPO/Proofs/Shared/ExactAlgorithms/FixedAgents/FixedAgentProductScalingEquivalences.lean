import FairDivision.Definitions
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScalingData
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScalingBits

/-! Positive-common-scaling proof service, independent of the legacy finite search.
All six proof bodies are moved unchanged from FixedAgentProductScaling. -/

set_option autoImplicit false
namespace FairDivision.FE
open FairDivision.Optimization

private theorem fixedAgentProductScaledValues_real_eq {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    (fixedAgentProductScaledValues v i g : ℝ) =
      (fixedAgentProductDenominator v : ℝ) * (v i g : ℝ) := by
  simp [fixedAgentProductScaledValues]

private theorem fixedAgentProductScaled_additiveValue {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (B : Finset (Fin m)) :
    additiveValue (fun a g => (fixedAgentProductScaledValues v a g : ℝ)) i B =
      (fixedAgentProductDenominator v : ℝ) *
        additiveValue (fun a g => (v a g : ℝ)) i B := by
  simp only [additiveValue]
  simp_rw [fixedAgentProductScaledValues_real_eq v i]
  rw [Finset.mul_sum]

private theorem fixedAgentProductScaled_fractionalValue {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (x : Fin n → Fin m → ℝ)
    (i : Fin n) :
    fractionalValue (fun a g => (fixedAgentProductScaledValues v a g : ℝ)) x i =
      (fixedAgentProductDenominator v : ℝ) *
        fractionalValue (fun a g => (v a g : ℝ)) x i := by
  simp only [fractionalValue]
  simp_rw [fixedAgentProductScaledValues_real_eq v i]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- Positive common scaling preserves EF[1,1] in both directions. -/
theorem fixedAgentProductScaled_ef11_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    IsEF11 (additiveAsBundleValue
      (fun i g => (fixedAgentProductScaledValues v i g : ℝ))) A ↔
    IsEF11 (additiveAsBundleValue
      (fun i g => (v i g : ℝ))) A := by
  have hD : (0 : ℝ) < fixedAgentProductDenominator v := by
    exact_mod_cast fixedAgentProductDenominator_pos v
  constructor
  · intro h i j
    obtain ⟨C, G, hC, hG, hineq⟩ := h i j
    refine ⟨C, G, hC, hG, ?_⟩
    dsimp [additiveAsBundleValue] at hineq ⊢
    rw [fixedAgentProductScaled_additiveValue,
      fixedAgentProductScaled_additiveValue] at hineq
    exact le_of_mul_le_mul_left hineq hD
  · intro h i j
    obtain ⟨C, G, hC, hG, hineq⟩ := h i j
    refine ⟨C, G, hC, hG, ?_⟩
    dsimp [additiveAsBundleValue] at hineq ⊢
    rw [fixedAgentProductScaled_additiveValue,
      fixedAgentProductScaled_additiveValue]
    exact mul_le_mul_of_nonneg_left hineq hD.le

/-- Positive common scaling preserves constrained fractional Pareto
optimality in both directions. -/
theorem fixedAgentProductScaled_fpo_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    IsConstrainedFPO
      (fun i g => (fixedAgentProductScaledValues v i g : ℝ)) A ↔
    IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  have hD : (0 : ℝ) < fixedAgentProductDenominator v := by
    exact_mod_cast fixedAgentProductDenominator_pos v
  constructor
  · intro h x hx ⟨hweak, i, hstrict⟩
    apply h x hx
    constructor
    · intro j
      rw [fixedAgentProductScaled_additiveValue,
        fixedAgentProductScaled_fractionalValue]
      exact mul_le_mul_of_nonneg_left (hweak j) hD.le
    · refine ⟨i, ?_⟩
      rw [fixedAgentProductScaled_additiveValue,
        fixedAgentProductScaled_fractionalValue]
      exact mul_lt_mul_of_pos_left hstrict hD
  · intro h x hx ⟨hweak, i, hstrict⟩
    apply h x hx
    constructor
    · intro j
      have hj := hweak j
      rw [fixedAgentProductScaled_additiveValue,
        fixedAgentProductScaled_fractionalValue] at hj
      exact le_of_mul_le_mul_left hj hD
    · refine ⟨i, ?_⟩
      have hi := hstrict
      rw [fixedAgentProductScaled_additiveValue,
        fixedAgentProductScaled_fractionalValue] at hi
      exact lt_of_mul_lt_mul_left hi hD.le

/-- Positive common scaling also preserves the exact-balance swap
comparison. -/
theorem fixedAgentProductScaled_swapEF_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    IsSwapEF (fun i g => (fixedAgentProductScaledValues v i g : ℝ)) A ↔
      IsSwapEF (fun i g => (v i g : ℝ)) A := by
  have hD : (0 : ℝ) < fixedAgentProductDenominator v := by
    exact_mod_cast fixedAgentProductDenominator_pos v
  constructor
  · intro h i j
    rcases h i j with hno | ⟨itemI, hitemI, itemJ, hitemJ, hswap⟩
    · left
      rw [fixedAgentProductScaled_additiveValue,
        fixedAgentProductScaled_additiveValue] at hno
      exact le_of_mul_le_mul_left hno hD
    · right
      refine ⟨itemI, hitemI, itemJ, hitemJ, ?_⟩
      rw [fixedAgentProductScaled_additiveValue,
        fixedAgentProductScaled_additiveValue] at hswap
      exact le_of_mul_le_mul_left hswap hD
  · intro h i j
    rcases h i j with hno | ⟨itemI, hitemI, itemJ, hitemJ, hswap⟩
    · left
      rw [fixedAgentProductScaled_additiveValue,
        fixedAgentProductScaled_additiveValue]
      exact mul_le_mul_of_nonneg_left hno hD.le
    · right
      refine ⟨itemI, hitemI, itemJ, hitemJ, ?_⟩
      rw [fixedAgentProductScaled_additiveValue,
        fixedAgentProductScaled_additiveValue]
      exact mul_le_mul_of_nonneg_left hswap hD.le

end FairDivision.FE
