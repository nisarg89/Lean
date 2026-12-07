import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedOriginalRowUtility
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedProjectedUtility
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRetainedUtility
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyUtilityCore

/-!
# Averaging original-copy utility into the retained source row

An original agent copy values only copied source goods and universal
goods. The raw source projection dominates average copied-good
utility, deleting forbidden edges loses no source utility, and the
universal-good mass of each copy is at most `θ+e`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The average own utility of the `k` original copies is no larger
than the retained source-row utility plus universal-good mass error. -/
theorem expandedOriginalCopy_averageUtility_le_retained {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (q : Fin n → ℝ)
    (θ e : ℝ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (hx0 : ∀ a g, 0 ≤ x a g)
    (hk : 0 < k) (i : Fin n)
    (hUniversal : ∀ a : Fin k,
      bundleMass x (expandedUniversalSet n k T d)
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤ θ + e) :
    (∑ a : Fin k,
      crossValue (expandedSquareValueExplicit (d := d) u) x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))) /
      (k : ℝ) ≤
    (∑ g : Fin n,
      u i g * expandedRetainedSourceMass (d := d) u q x i g) +
      θ + e := by
  classical
  let C : Fin k → ℝ := fun a =>
    ∑ g : Fin n, ∑ c : Fin k,
      x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) *
        u i g
  let V : Fin k → ℝ := fun a =>
    bundleMass x (expandedUniversalSet n k T d)
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdecomp (a : Fin k) :
      crossValue (expandedSquareValueExplicit (d := d) u) x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) =
      C a + V a := by
    rw [expandedOriginalCopy_utility_decomposition]
    rw [expandedOriginalCopy_universal_sum_eq_bundleMass]
  have hcopy : (∑ a : Fin k, C a) / k ≤
      ∑ g : Fin n, u i g * expandedProjectedSourceMass (d := d) x i g :=
    expandedProjectedSourceMass_copiedUtility_le u x hu0 hx0 hk i
  have hretained := expandedRetainedSourceMass_utility_eq_projected (d := d) u q x hu0 i
  have hOriginal : (∑ a : Fin k, C a) / k ≤
      ∑ g : Fin n, u i g * expandedRetainedSourceMass (d := d) u q x i g := by
    rw [hretained]
    exact hcopy
  have hAverage := originalCopy_averageUtility_le hk
    (fun a => crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedAgentCode n k T (.inl (.inl (i, a)))))
    C V 1 (θ + e) (∑ g, u i g * expandedRetainedSourceMass (d := d) u q x i g)
    (by norm_num) (by intro a; simpa only [one_mul] using hdecomp a)
    hOriginal hUniversal
  simpa only [one_mul, add_assoc] using hAverage

end FairDivision.FE.Hardness
