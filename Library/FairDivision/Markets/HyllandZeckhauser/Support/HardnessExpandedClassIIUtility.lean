import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedClassIUtility

/-!
# Class-(ii) utility gap in the explicit expanded market

A class-(ii) source buyer has a valuation row dominated by her
class-(i) partner. This remains true after copying and adding the
universal and balancing goods; envy then transfers the class-(i) bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Source row domination survives the expanded-market copy coding. -/
theorem expandedOriginal_row_le {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i b : Fin n) (a c : Fin k)
    (hdom : ∀ h, u i h ≤ u b h)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) g ≤
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (b, c)))) g := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((⟨h, copy⟩ | universal) | zero)
  · simpa [expandedSquareValueExplicit, expandedValue, code] using hdom h
  · simp [expandedSquareValueExplicit, expandedValue, code]
  · simp [expandedSquareValueExplicit, expandedValue, code]

/-- The copied class-(ii) original agent inherits the manuscript's
`11/12+θ+4e` bound from a copied class-(i) partner. -/
theorem expandedClassII_ownValue_bound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (e θ : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (i b : Fin n) (a c : Fin k)
    (hdom : ∀ h, u i h ≤ u b h)
    (hb : crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (b, c))))
      (expandedAgentCode n k T (Sum.inl (Sum.inl (b, c)))) ≤
        11 / 12 + θ + 3 * e) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤
        11 / 12 + θ + 4 * e := by
  exact classII_ownValue_bound
    (expandedSquareValueExplicit (d := d) u) x e θ hx hEF
    (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
    (expandedAgentCode n k T (Sum.inl (Sum.inl (b, c))))
    (expandedOriginal_row_le u i b a c hdom) hb

end FairDivision.FE.Hardness
