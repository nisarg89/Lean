import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedClassIIIRow
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSourceClassUtilities

/-!
# Class-(iii) utility gap in the explicit expanded market

The source construction supplies identical class-(iii) populations and
a high-good supply no larger than half their size. This theorem lifts
those finite promises through the copied market and applies the
population-average utility estimate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Copying preserves a source high-good supply bounded by half of
its population. -/
theorem expandedOriginalGroup_ratio_half {n k T d : ℕ}
    (C H : Finset (Fin n))
    (hsource : (H.card : ℝ) ≤ (C.card : ℝ) / 2) :
    ((expandedOriginalGoodSet n k T d H).card : ℝ) ≤
      ((expandedOriginalAgentSet n k T C).card : ℝ) / 2 := by
  rw [expandedOriginalGoodSet_card, expandedOriginalAgentSet_card]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hscaled := mul_nonneg (sub_nonneg.mpr hsource) hk
  push_cast
  nlinarith

/-- The copied class-(iii) source group satisfies the manuscript's
`3/4+θ+2e` own-utility bound in any additively envy-free matching. -/
theorem expandedClassIII_ownValue_bound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (e θ : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hk : 0 < k) (hθ : 0 ≤ θ) (he : 0 ≤ e)
    (C H : Finset (Fin n))
    (i : Fin n) (hi : i ∈ C)
    (hrows : ∀ i' ∈ C, ∀ h, u i' h = u i h)
    (hhigh : ∀ i' ∈ C, ∀ h,
      u i' h ≤ if h ∈ H then (1 : ℝ) else 1 / 2)
    (hsupply : (H.card : ℝ) ≤ (C.card : ℝ) / 2)
    (hratio : (universalGoodCount n k d : ℝ) ≤ (n * k : ℝ) * θ)
    (a : Fin k) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤
        3 / 4 + θ + 2 * e := by
  let C' := expandedOriginalAgentSet n k T C
  let H' := expandedOriginalGoodSet n k T d H
  let U' := expandedUniversalSet n k T d
  let target := expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))
  have hC : C.Nonempty := ⟨i, hi⟩
  have hC' : C'.Nonempty := by
    apply Finset.card_pos.mp
    rw [show C' = expandedOriginalAgentSet n k T C from rfl,
      expandedOriginalAgentSet_card]
    exact Nat.mul_pos (Finset.card_pos.mpr hC) hk
  have hn : 0 < n := by
    have hiLt := i.isLt
    omega
  have hcopiedRows : ∀ r ∈ C', ∀ g,
      expandedSquareValueExplicit (d := d) u target g =
      expandedSquareValueExplicit (d := d) u r g := by
    intro r hr g
    obtain ⟨⟨i', a'⟩, hmem, hrEq⟩ := Finset.mem_image.mp hr
    have hi' : i' ∈ C := (Finset.mem_product.mp hmem).1
    rw [← hrEq]
    exact expandedOriginal_rows_identical u i i' a a'
      (fun h => (hrows i' hi' h).symm) g
  have hrow : ∀ r ∈ C',
      crossValue (expandedSquareValueExplicit (d := d) u) x r r ≤
        1 / 2 + (1 / 2) * bundleMass x H' r +
          (1 / 2) * bundleMass x U' r := by
    intro r hr
    obtain ⟨⟨i', a'⟩, hmem, hrEq⟩ := Finset.mem_image.mp hr
    have hi' : i' ∈ C := (Finset.mem_product.mp hmem).1
    rw [← hrEq]
    exact expandedClassIII_crossValue_bound u x hx i' a' H
      (hhigh i' hi') _
  have hH : (H'.card : ℝ) ≤ (C'.card : ℝ) / 2 :=
    expandedOriginalGroup_ratio_half C H hsupply
  have hU : ∀ r ∈ C', bundleMass x U' r ≤ θ + e := by
    intro r _
    exact expandedUniversalMass_le_theta_add_envy u x e θ hx hEF
      hn hk hratio r
  exact classIII_ownValue_bound
    (expandedSquareValueExplicit (d := d) u) x e θ hx hEF
    C' H' U' hC' target hcopiedRows hrow hH hU hθ he

end FairDivision.FE.Hardness
