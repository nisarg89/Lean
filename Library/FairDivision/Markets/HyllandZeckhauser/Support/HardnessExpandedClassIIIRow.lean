import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedClassIIUtility

/-!
# Class-(iii) high-good row bound in the expanded market

The restricted-HZ source's class-(iii) buyer values its high goods at
most one and every other original good at most one half. In the expanded
market the universal goods have value one and the balancing goods zero.
This direct table inequality is the input to the compiled population
supply estimate for class (iii).
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The expanded class-(iii) valuation row is bounded by a half-unit
baseline plus half-unit indicators for copied high and universal goods. -/
theorem expandedClassIII_row_le_half_indicators {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i : Fin n) (a : Fin k) (H : Finset (Fin n))
    (hsource : ∀ h,
      u i h ≤ if h ∈ H then (1 : ℝ) else 1 / 2)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) g ≤
      1 / 2 +
        (if g ∈ expandedOriginalGoodSet n k T d H then (1 / 2 : ℝ) else 0) +
        (if g ∈ expandedUniversalSet n k T d then (1 / 2 : ℝ) else 0) := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((⟨h, copy⟩ | universal) | zero)
  · by_cases hh : h ∈ H
    · have hs := hsource h
      simp [hh] at hs
      simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
        expandedUniversalSet, expandedValue, code, hh] <;> norm_num <;> linarith
    · have hs := hsource h
      simp [hh] at hs
      simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
        expandedUniversalSet, expandedValue, code, hh] <;> norm_num <;> linarith
  · simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
      expandedUniversalSet, expandedValue, code] <;> norm_num
  · simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
      expandedUniversalSet, expandedValue, code]

/-- A half-unit pointwise baseline converts to a bundle bound by the
unit row mass and the two selected good-set masses. -/
theorem crossValue_le_half_plus_twoMasses {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (i j : Fin A) (H U : Finset (Fin A))
    (hrow : ∀ g,
      w i g ≤ 1 / 2 +
        (if g ∈ H then (1 / 2 : ℝ) else 0) +
        (if g ∈ U then (1 / 2 : ℝ) else 0)) :
    crossValue w x i j ≤
      1 / 2 + (1 / 2) * bundleMass x H j +
        (1 / 2) * bundleMass x U j := by
  classical
  unfold crossValue bundleMass
  calc
    (∑ g : Fin A, x j g * w i g) ≤
        ∑ g : Fin A, x j g *
          (1 / 2 +
            (if g ∈ H then (1 / 2 : ℝ) else 0) +
            (if g ∈ U then (1 / 2 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_left (hrow g) (hx.1 j g)
    _ = 1 / 2 + (1 / 2) * (∑ g ∈ H, x j g) +
          (1 / 2) * (∑ g ∈ U, x j g) := by
      simp [mul_add, Finset.sum_add_distrib, Finset.sum_ite,
        ← Finset.sum_mul, hx.2.1 j]
      ring

/-- The actual expanded class-(iii) row has the paper's required
high-good/universal-good mass estimate on every bundle. -/
theorem expandedClassIII_crossValue_bound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (i : Fin n) (a : Fin k) (H : Finset (Fin n))
    (hsource : ∀ h,
      u i h ≤ if h ∈ H then (1 : ℝ) else 1 / 2)
    (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) j ≤
      1 / 2 + (1 / 2) *
        bundleMass x (expandedOriginalGoodSet n k T d H) j +
        (1 / 2) * bundleMass x (expandedUniversalSet n k T d) j := by
  exact crossValue_le_half_plus_twoMasses
    (expandedSquareValueExplicit (d := d) u) x hx
    (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) j
    (expandedOriginalGoodSet n k T d H)
    (expandedUniversalSet n k T d)
    (expandedClassIII_row_le_half_indicators u i a H hsource)

end FairDivision.FE.Hardness
