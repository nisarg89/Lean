import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedPopulations
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInterpolationDominance
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessUtilityComparison

/-!
# Global utility gap in the expanded robustness market

Once the restricted-HZ source classes bound all original copies, the
additional reference agents are controlled by universal-good supply,
and every interpolation row is dominated by its original endpoint.
This is the paper's final utility-gap deduction before the price bounds.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Pointwise interpolation domination in the explicit square coding. -/
theorem expandedSquareValueExplicit_interpolation_le_original
    {n k T d : ℕ} (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i : Fin n) (t : Fin (2 * T - 1)) (c : Fin k)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inr (i, t))) g ≤
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, c)))) g := by
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  simpa [expandedSquareValueExplicit] using
    expandedValue_interpolation_le_original u hsource i t c (code.symm g)

/-- If all original copies satisfy the source-class `11/12+θ+4e`
bound, then every expanded-market agent is uniformly below utility
one by the manuscript's constant `δ=1/24`. -/
theorem expandedUtilityGap_of_originalBounds {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (e θ : ℝ) (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hn : 0 < n) (hk : 0 < k)
    (hratio : (universalGoodCount n k d : ℝ) ≤ (n * k : ℝ) * θ)
    (hθ : θ ≤ 1 / 1200) (he : e ≤ 1 / 1200)
    (horiginal : ∀ i : Fin n, ∀ c : Fin k,
      crossValue (expandedSquareValueExplicit (d := d) u) x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, c))))
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, c)))) ≤
          11 / 12 + θ + 4 * e)
    (a : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x a a ≤
      1 - 1 / 24 := by
  let code := expandedAgentCode n k T
  have ha : code (code.symm a) = a := code.apply_symm_apply a
  rw [← ha]
  rcases code.symm a with ((a' | a') | a')
  · rcases a' with ⟨i, c⟩
    have h := horiginal i c
    linarith
  · rcases a' with ⟨i, c⟩
    have hmass := expandedUniversalMass_le_theta_add_envy u x e θ
      hx hEF hn hk hratio (code (Sum.inl (Sum.inr (i, c))))
    have hval := expandedReference_crossValue_eq_bundleMass (d := d) u x
      (i, c) (code (Sum.inl (Sum.inr (i, c))))
    linarith
  · rcases a' with ⟨i, t⟩
    let c : Fin k := ⟨0, hk⟩
    have hdom : ∀ g,
        expandedSquareValueExplicit (d := d) u
          (code (Sum.inr (i, t))) g ≤
        expandedSquareValueExplicit (d := d) u
          (code (Sum.inl (Sum.inl (i, c)))) g := by
      intro g
      exact expandedSquareValueExplicit_interpolation_le_original
        u hsource i t c g
    have hcomp := ownValue_le_dominatingAgent_add_envy
      (expandedSquareValueExplicit (d := d) u) x e hx hEF
      (code (Sum.inr (i, t)))
      (code (Sum.inl (Sum.inl (i, c)))) hdom
    have hbase := horiginal i c
    linarith

end FairDivision.FE.Hardness
