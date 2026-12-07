import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessUniversalPriceQuantitative

/-!
# Price at a maximum welfare weight

The reciprocal-size lower bound proves that the universal good price is
positive. The manuscript also needs its sharper form at a maximum-weight
agent to compare the largest welfare weight with the largest spending.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A normalized supporting-price witness has a maximum-weight agent
whose welfare-weighted utility gap is paid for by any universal good. -/
theorem exists_maxWeight_universalPrice_half {A : ℕ} (hA : 0 < A)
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
    ∃ imax : Fin A,
      (∀ i, α i ≤ α imax) ∧
      1 / (A : ℝ) ≤ α imax ∧
      δ * α imax ≤ 2 * p g := by
  classical
  obtain ⟨imax, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin A)) α
      ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  have hmax' : ∀ i, α i ≤ α imax :=
    fun i => hmax i (Finset.mem_univ _)
  have hrecip : 1 / (A : ℝ) ≤ α imax :=
    maxWeight_ge_reciprocal hA α (α imax) hαsum hmax'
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
  exact ⟨imax, hmax', hrecip, by linarith⟩

end FairDivision.FE.Hardness
