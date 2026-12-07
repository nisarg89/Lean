import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessUniversalPriceBridge

/-!
# Quantitative universal-good price bound

This combines the common-improvement dual's normalized welfare weights,
the global utility gap, and its total slack bound. The market-specific
source-class estimates enter only through the utility-gap premise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's normalized dual yields a positive universal-good
price whenever its total slack is at most half the welfare-weighted
utility gap. -/
theorem universalGood_price_lower_reciprocal {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (hα : ∀ i, 0 ≤ α i)
    (hαsum : (∑ i : Fin A, α i) = 1)
    (hp : ∀ g, 0 ≤ p g)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (hsnonneg : ∀ i, 0 ≤ s i)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hU : ∀ i, crossValue w x i i ≤ 1 - δ)
    (hS : (∑ i : Fin A, s i) ≤ δ / (2 * (A : ℝ)))
    (g : Fin A) (hgood : ∀ i, w i g = 1) :
    δ / (2 * (A : ℝ)) ≤ p g := by
  classical
  obtain ⟨imax, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin A)) α
      ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  have hrecip : 1 / (A : ℝ) ≤ α imax :=
    maxWeight_ge_reciprocal hA α (α imax) hαsum
      (fun i => hmax i (Finset.mem_univ _))
  have hsingle : s imax ≤ ∑ i : Fin A, s i :=
    Finset.single_le_sum (fun j _ => hsnonneg j) (Finset.mem_univ imax)
  have hsmall : s imax ≤ δ * α imax / 2 := by
    calc
      s imax ≤ ∑ i : Fin A, s i := hsingle
      _ ≤ δ / (2 * (A : ℝ)) := hS
      _ = δ * (1 / (A : ℝ)) / 2 := by ring
      _ ≤ δ * α imax / 2 := by gcongr
  have hprice := universalGood_price_lower_half w x α ξ p s hx hp
    hsupport hα δ (α imax) hU imax g rfl hsmall (hgood imax)
  calc
    δ / (2 * (A : ℝ)) = δ * (1 / (A : ℝ)) / 2 := by ring
    _ ≤ δ * α imax / 2 := by gcongr
    _ ≤ p g := hprice

end FairDivision.FE.Hardness
