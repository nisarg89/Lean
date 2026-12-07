import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedSourceGroups

/-!
# Class-(i) source valuation domination in the expanded market

A source floor buyer's value is bounded by the value of her associated
reference anchor plus an indicator for the low and middle goods.
This module transports that direct table comparison through the explicit
copy coding. The restricted-HZ source theorem must still supply its
finite groups and row comparisons.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A pointwise row bound by another row plus a good-set indicator
implies the corresponding bundle-value inequality. -/
theorem crossValue_le_reference_add_bundleMass {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (i b j : Fin A)
    (L : Finset (Fin A)) (hx : IsMatchingFractional x)
    (hdom : ∀ g, w i g ≤ w b g + if g ∈ L then (1 : ℝ) else 0) :
    crossValue w x i j ≤ crossValue w x b j + bundleMass x L j := by
  classical
  unfold crossValue bundleMass
  calc
    (∑ g : Fin A, x j g * w i g) ≤
        ∑ g : Fin A,
          x j g * (w b g + if g ∈ L then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_left (hdom g) (hx.1 j g)
    _ = (∑ g : Fin A, x j g * w b g) +
        (∑ g ∈ L, x j g) := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_ite]

/-- The copied class-(i) row is pointwise bounded by the copied
reference-anchor row and the copied low/middle-good indicator. -/
theorem expandedClassI_row_le_reference_add_low {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i b : Fin n) (a c : Fin k)
    (G L : Finset (Fin n))
    (hb : ∀ h : Fin n, u b h = if h ∈ G then 1 else 0)
    (hi : ∀ h : Fin n,
      u i h ≤ (if h ∈ G then (1 : ℝ) else 0) +
        (if h ∈ L then (1 : ℝ) else 0))
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) g ≤
      expandedSquareValueExplicit (d := d) u
        (expandedAgentCode n k T (Sum.inl (Sum.inl (b, c)))) g +
        if g ∈ expandedOriginalGoodSet n k T d L then (1 : ℝ) else 0 := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((⟨h, copy⟩ | universal) | zero)
  · simpa [expandedSquareValueExplicit, expandedOriginalGoodSet,
      expandedValue, code, hb h] using hi h
  · simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
      expandedValue, code]
  · simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
      expandedValue, code]

/-- A copied class-(i) agent's bundle value is bounded by her
reference-anchor value plus low/middle-good mass. -/
theorem expandedClassI_crossValue_le_reference_add_low {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (i b : Fin n) (a c : Fin k)
    (G L : Finset (Fin n))
    (hb : ∀ h : Fin n, u b h = if h ∈ G then 1 else 0)
    (hi : ∀ h : Fin n,
      u i h ≤ (if h ∈ G then (1 : ℝ) else 0) +
        (if h ∈ L then (1 : ℝ) else 0))
    (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) j ≤
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (b, c)))) j +
      bundleMass x (expandedOriginalGoodSet n k T d L) j := by
  exact crossValue_le_reference_add_bundleMass
    (expandedSquareValueExplicit (d := d) u) x
    (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
    (expandedAgentCode n k T (Sum.inl (Sum.inl (b, c)))) j
    (expandedOriginalGoodSet n k T d L) hx
    (expandedClassI_row_le_reference_add_low u i b a c G L hb hi)

end FairDivision.FE.Hardness
