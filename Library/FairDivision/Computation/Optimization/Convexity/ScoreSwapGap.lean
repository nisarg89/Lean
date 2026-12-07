import FairDivision.Computation.Optimization.Convexity.SwapWelfare
import FairDivision.Computation.Optimization.Convexity.ScoreMax

/-!
# Bundle-swap gain under a prefix-score maximizer

Score maximality bounds the unperturbed weighted-welfare gain of any
complete-bundle swap by the price-prefix perturbation bound.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- No bundle swap can improve unperturbed weighted welfare by more than
the uniform prefix-score error. -/
theorem scoreMax_swap_gain_le {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps M : ℝ)
    (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (A : Allocation n m) (hA : IsScoreMax v α p eps A)
    (i j : Fin n) :
    weightedWelfare v α (integralFractional (swapBundles A i j)) -
      weightedWelfare v α (integralFractional A) ≤
        eps * pricePrefixBound n m M := by
  have hswap : IsBalanced (swapBundles A i j) :=
    swapBundles_balanced A hA.1 i j
  have hscore := hA.2 (swapBundles A i j) hswap
  have hpotA := pricePrefixPotential_le_bound p A M hM hp
  have hpotSwap := pricePrefixPotential_nonneg p (swapBundles A i j)
  have hmulA := mul_le_mul_of_nonneg_left hpotA heps
  have hmulSwap := mul_nonneg heps hpotSwap
  unfold balancedScore at hscore
  linarith

end FairDivision.Optimization
