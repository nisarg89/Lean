import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedForbiddenSubset
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessAllowedMatching

/-!
# Hall matching on allowed source edges

The expanded copied-column count and forbidden-mass bound imply the
manuscript's source Hall inequality. Its integer cardinality argument
then gives a perfect matching supported on source-allowed pairs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open scoped Classical

/-- The source allowed graph has a perfect matching once the number of
copies exceeds the interpolation population and forbidden mass. -/
theorem expandedSource_allowedMatching_of_forbiddenMassGap {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ h, 0 ≤ p h)
    (hu : ∀ i g, 0 ≤ u i g)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (hk : (0 : ℝ) < k)
    (hgap : (interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d) u x p ρ < k) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧
      ∀ g, expandedSourceCutoffPrice (d := d) p ρ c₀ g = 0 ∨
        0 < u (f g) g := by
  classical
  let q : Fin n → ℝ := expandedSourceCutoffPrice (d := d) p ρ c₀
  have hqnonneg : ∀ g, 0 ≤ q g := fun g =>
    expandedSourceCutoffPrice_nonneg (d := d) p ρ hp c₀ g
  apply exists_allowed_matching_of_mass_bound u q
    (k : ℝ) (interpolationCount n T : ℝ)
    (expandedForbiddenMass (d := d) u x p ρ) hk hgap hqnonneg
  intro J hpos
  let N := J.biUnion (hzAllowedNeighbors u q)
  have hq (g : Fin n) (hg : g ∈ J) :
      expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0 :=
    ne_of_gt (hpos g hg)
  have hneighbor (g : Fin n) (hg : g ∈ J) (i : Fin n)
      (huig : 0 < u i g) : i ∈ N := by
    apply Finset.mem_biUnion.mpr
    refine ⟨g, hg, ?_⟩
    simp [hzAllowedNeighbors, huig]
  have hcount := expandedPositiveCopies_mass_le_populations
    u x p ρ hx hp hu hidentical c₀ J N hq hneighbor
  have hforbidden := expandedForbiddenCopiedSubset_le
    (d := d) u x p ρ hx J
  change (k : ℝ) * (J.card : ℝ) ≤
    (k : ℝ) * (N.card : ℝ) +
      (interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d) u x p ρ
  push_cast at hcount
  nlinarith

end FairDivision.FE.Hardness
