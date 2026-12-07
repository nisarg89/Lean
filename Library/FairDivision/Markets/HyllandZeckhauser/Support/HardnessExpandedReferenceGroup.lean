import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedSourceGroups
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReferenceGroup

/-!
# Reference-group utility gap in the actual expanded market

The first source-specific utility bound is now expressed using the
explicitly indexed three-population market. Source reference agents
with one common indicator valuation are copied `k` times, and the
source's two-thirds supply promise survives that copying.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Two original copies of agents with the same source reference-group
indicator valuation have identical rows in the expanded market. -/
theorem expandedSourceReference_rows_identical {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i i' : Fin n) (a a' : Fin k) (G : Finset (Fin n))
    (hi : ∀ h : Fin n, u i h = if h ∈ G then 1 else 0)
    (hi' : ∀ h : Fin n, u i' h = if h ∈ G then 1 else 0)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) g =
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i', a')))) g := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((g' | g') | g')
  · rcases g' with ⟨h, c⟩
    simp [expandedSquareValueExplicit, expandedValue, code, hi h, hi' h]
  · simp [expandedSquareValueExplicit, expandedValue, code]
  · simp [expandedSquareValueExplicit, expandedValue, code]

/-- The paper's `2/3+θ+2e` bound for a copied source reference group,
now derived from the actual expanded market and the source two-thirds
supply promise. -/
theorem expandedSourceReferenceGroup_crossValue_bound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (e θ : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (S G : Finset (Fin n)) (hS : S.Nonempty) (hk : 0 < k)
    (hsource : ∀ i ∈ S, ∀ h : Fin n,
      u i h = if h ∈ G then 1 else 0)
    (hsupply : (G.card : ℝ) ≤ (S.card : ℝ) * (2 / 3 : ℝ))
    (hratio : (universalGoodCount n k d : ℝ) ≤ (n * k : ℝ) * θ)
    (i : Fin n) (hi : i ∈ S) (a : Fin k)
    (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) j ≤
        2 / 3 + θ + 2 * e := by
  let S' := expandedOriginalAgentSet n k T S
  let G' := expandedOriginalGoodSet n k T d G
  let U' := expandedUniversalSet n k T d
  have hn : 0 < n := by
    obtain ⟨r, _⟩ := hS
    have hr := r.isLt
    omega
  have hS' : S'.Nonempty := by
    apply Finset.card_pos.mp
    rw [show S' = expandedOriginalAgentSet n k T S from rfl,
      expandedOriginalAgentSet_card]
    exact Nat.mul_pos (Finset.card_pos.mpr hS) hk
  have hrows : ∀ r ∈ S', ∀ g,
      expandedSquareValueExplicit (d := d) u
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) g =
      expandedSquareValueExplicit (d := d) u r g := by
    intro r hr g
    obtain ⟨⟨i', a'⟩, hmem, hrEq⟩ := Finset.mem_image.mp hr
    have hi' : i' ∈ S := (Finset.mem_product.mp hmem).1
    rw [← hrEq]
    exact expandedSourceReference_rows_identical u i i' a a' G
      (hsource i hi) (hsource i' hi') g
  have hvalue : ∀ r ∈ S',
      crossValue (expandedSquareValueExplicit (d := d) u) x r r =
        bundleMass x G' r + bundleMass x U' r := by
    intro r hr
    obtain ⟨⟨i', a'⟩, hmem, hrEq⟩ := Finset.mem_image.mp hr
    have hi' : i' ∈ S := (Finset.mem_product.mp hmem).1
    rw [← hrEq]
    exact expandedSourceReference_crossValue u x i' a' G
      (hsource i' hi') _
  have hG : (G'.card : ℝ) ≤ (S'.card : ℝ) * (2 / 3 : ℝ) := by
    exact expandedOriginalGroup_ratio S G hsupply
  have hU : ∀ r ∈ S', bundleMass x U' r ≤ θ + e := by
    intro r _
    exact expandedUniversalMass_le_theta_add_envy u x e θ hx hEF
      hn hk hratio r
  exact referenceGroup_crossValue_bound
    (expandedSquareValueExplicit (d := d) u) x e θ hx hEF
    S' G' U' hS'
    (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) j
    hrows hvalue hG hU

end FairDivision.FE.Hardness
