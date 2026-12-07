import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedClassIDomination
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedReferenceGroup
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSourceClassUtilities

/-!
# Class-(i) utility gap in the explicit expanded market

The restricted-HZ source supplies finite identical floor-buyer groups,
their reference anchors, and the low/middle supply bound. This module
combines those source promises with the actual copied market and the
proved population-average estimate. It does not assume equilibrium.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Equal source valuation rows stay equal after copying and adding
the universal and balancing goods. -/
theorem expandedOriginal_rows_identical {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i j : Fin n) (a c : Fin k)
    (hrows : ∀ h, u i h = u j h)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) g =
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (j, c)))) g := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((⟨h, copy⟩ | universal) | zero)
  · simp [expandedSquareValueExplicit, expandedValue, code, hrows h]
  · simp [expandedSquareValueExplicit, expandedValue, code]
  · simp [expandedSquareValueExplicit, expandedValue, code]

/-- The copied low/middle supply retains the source class-(i)
quarter-population bound. -/
theorem expandedOriginalGroup_ratio_quarter {n k T d : ℕ}
    (C L : Finset (Fin n))
    (hsource : (L.card : ℝ) ≤ (C.card : ℝ) / 4) :
    ((expandedOriginalGoodSet n k T d L).card : ℝ) ≤
      ((expandedOriginalAgentSet n k T C).card : ℝ) / 4 := by
  rw [expandedOriginalGoodSet_card, expandedOriginalAgentSet_card]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hscaled := mul_nonneg (sub_nonneg.mpr hsource) hk
  push_cast
  nlinarith

/-- The manuscript's class-(i) own-utility bound for an actual original
copy in the expanded market, conditional only on the corresponding
restricted-HZ source-group data. -/
theorem expandedClassI_ownValue_bound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (e θ : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hk : 0 < k)
    (C Sref G L : Finset (Fin n))
    (i b : Fin n) (hi : i ∈ C) (hb : b ∈ Sref)
    (hrows : ∀ i' ∈ C, ∀ h, u i' h = u i h)
    (hdom : ∀ h,
      u i h ≤ (if h ∈ G then (1 : ℝ) else 0) +
        (if h ∈ L then (1 : ℝ) else 0))
    (hSref : Sref.Nonempty)
    (hanchor : ∀ r ∈ Sref, ∀ h : Fin n,
      u r h = if h ∈ G then 1 else 0)
    (hGsupply : (G.card : ℝ) ≤ (Sref.card : ℝ) * (2 / 3 : ℝ))
    (hLsupply : (L.card : ℝ) ≤ (C.card : ℝ) / 4)
    (hratio : (universalGoodCount n k d : ℝ) ≤ (n * k : ℝ) * θ)
    (a : Fin k) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤
        11 / 12 + θ + 3 * e := by
  let C' := expandedOriginalAgentSet n k T C
  let L' := expandedOriginalGoodSet n k T d L
  let target := expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))
  let anchorCopy : Fin k := ⟨0, hk⟩
  have hC : C.Nonempty := ⟨i, hi⟩
  have hC' : C'.Nonempty := by
    apply Finset.card_pos.mp
    rw [show C' = expandedOriginalAgentSet n k T C from rfl,
      expandedOriginalAgentSet_card]
    exact Nat.mul_pos (Finset.card_pos.mpr hC) hk
  have hcopiedRows : ∀ r ∈ C', ∀ g,
      expandedSquareValueExplicit (d := d) u target g =
      expandedSquareValueExplicit (d := d) u r g := by
    intro r hr g
    obtain ⟨⟨i', a'⟩, hmem, hrEq⟩ := Finset.mem_image.mp hr
    have hi' : i' ∈ C := (Finset.mem_product.mp hmem).1
    rw [← hrEq]
    exact expandedOriginal_rows_identical u i i' a a'
      (fun h => (hrows i' hi' h).symm) g
  have hreference : ∀ r ∈ C', ∃ bcopy : Fin (expandedAgentCount n k T),
      crossValue (expandedSquareValueExplicit (d := d) u) x r r ≤
        crossValue (expandedSquareValueExplicit (d := d) u) x bcopy r +
          bundleMass x L' r ∧
      crossValue (expandedSquareValueExplicit (d := d) u) x bcopy r ≤
        2 / 3 + θ + 2 * e := by
    intro r hr
    obtain ⟨⟨i', a'⟩, hmem, hrEq⟩ := Finset.mem_image.mp hr
    have hi' : i' ∈ C := (Finset.mem_product.mp hmem).1
    refine ⟨expandedAgentCode n k T
      (Sum.inl (Sum.inl (b, anchorCopy))), ?_, ?_⟩
    · rw [← hrEq]
      exact expandedClassI_crossValue_le_reference_add_low
        u x hx i' b a' anchorCopy G L (hanchor b hb)
        (by intro h; rw [hrows i' hi' h]; exact hdom h) _
    · exact expandedSourceReferenceGroup_crossValue_bound
        u x e θ hx hEF Sref G hSref hk hanchor hGsupply hratio
        b hb anchorCopy r
  have hL : (L'.card : ℝ) ≤ (C'.card : ℝ) / 4 :=
    expandedOriginalGroup_ratio_quarter C L hLsupply
  exact classI_ownValue_bound
    (expandedSquareValueExplicit (d := d) u) x e θ hx hEF
    C' L' hC' target hcopiedRows hreference hL

end FairDivision.FE.Hardness
