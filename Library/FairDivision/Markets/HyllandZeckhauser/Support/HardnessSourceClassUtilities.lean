import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReferenceGroup
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessUtilityComparison

/-!
# Utility gaps for the restricted-HZ source classes

This module isolates the two population-average arguments in the robust
hardness proof. The construction of the named source populations and the
pointwise valuation comparisons are supplied by the restricted-HZ source
instance. No complexity or source-hardness claim is made here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's class-(i) bound. The group has identical valuations;
its low and middle goods have supply at most one quarter of its population,
and the reference-group-plus-universal value of every bundle is bounded by
the preceding reference-group argument. -/
theorem classI_ownValue_bound {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e θ : ℝ)
    (hx : IsMatchingFractional x) (hEF : AdditiveEF e w x)
    (S L : Finset (Fin A)) (hS : S.Nonempty) (i : Fin A)
    (hrows : ∀ r ∈ S, ∀ g, w i g = w r g)
    (hreference : ∀ r ∈ S, ∃ b : Fin A,
      crossValue w x r r ≤ crossValue w x b r + bundleMass x L r ∧
      crossValue w x b r ≤ 2 / 3 + θ + 2 * e)
    (hL : (L.card : ℝ) ≤ (S.card : ℝ) / 4) :
    crossValue w x i i ≤ 11 / 12 + θ + 3 * e := by
  have hsum :
      (∑ r ∈ S, crossValue w x r r) ≤
        (S.card : ℝ) * (2 / 3 + θ + 2 * e) +
          (∑ r ∈ S, bundleMass x L r) := by
    calc
      (∑ r ∈ S, crossValue w x r r) ≤
          ∑ r ∈ S, ((2 / 3 + θ + 2 * e) + bundleMass x L r) := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨b, hsplit, href⟩ := hreference r hr
        linarith
      _ = _ := by simp [Finset.sum_add_distrib, mul_add]
  have hsupply := groupBundleMass_le_supply x hx S L
  have htotal :
      (∑ r ∈ S, crossValue w x r r) ≤
        (S.card : ℝ) * (11 / 12 + θ + 2 * e) := by
    nlinarith
  have h := identicalGroup_ownValue_le w x e
    (11 / 12 + θ + 2 * e) hEF S hS i hrows htotal
  linarith

/-- Pointwise domination transfers the class-(i) bound to a class-(ii)
agent, with one further envy error. -/
theorem classII_ownValue_bound {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e θ : ℝ)
    (hx : IsMatchingFractional x) (hEF : AdditiveEF e w x)
    (i b : Fin A) (hdom : ∀ g, w i g ≤ w b g)
    (hb : crossValue w x b b ≤ 11 / 12 + θ + 3 * e) :
    crossValue w x i i ≤ 11 / 12 + θ + 4 * e := by
  have h := ownValue_le_dominatingAgent_add_envy w x e hx hEF i b hdom
  linarith

/-- The manuscript's class-(iii) high-good supply argument. Each row has
unit mass; the displayed `hrow` is the direct valuation-table inequality
for high, other original, and universal goods. -/
theorem classIII_ownValue_bound {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e θ : ℝ)
    (hx : IsMatchingFractional x) (hEF : AdditiveEF e w x)
    (S H U : Finset (Fin A)) (hS : S.Nonempty) (i : Fin A)
    (hrows : ∀ r ∈ S, ∀ g, w i g = w r g)
    (hrow : ∀ r ∈ S,
      crossValue w x r r ≤
        1 / 2 + (1 / 2) * bundleMass x H r +
          (1 / 2) * bundleMass x U r)
    (hH : (H.card : ℝ) ≤ (S.card : ℝ) / 2)
    (hU : ∀ r ∈ S, bundleMass x U r ≤ θ + e)
    (hθ : 0 ≤ θ) (he : 0 ≤ e) :
    crossValue w x i i ≤ 3 / 4 + θ + 2 * e := by
  have hhigh := groupBundleMass_le_supply x hx S H
  have huniversal :
      (∑ r ∈ S, bundleMass x U r) ≤ (S.card : ℝ) * (θ + e) := by
    calc
      (∑ r ∈ S, bundleMass x U r) ≤
          ∑ _r ∈ S, (θ + e) := by
        apply Finset.sum_le_sum
        intro r hr
        exact hU r hr
      _ = _ := by simp [mul_add]
  have hsum :
      (∑ r ∈ S, crossValue w x r r) ≤
        (S.card : ℝ) / 2 +
          (1 / 2) * (∑ r ∈ S, bundleMass x H r) +
            (1 / 2) * (∑ r ∈ S, bundleMass x U r) := by
    calc
      (∑ r ∈ S, crossValue w x r r) ≤
          ∑ r ∈ S,
            ((1 / 2 + (1 / 2) * bundleMass x H r) +
              (1 / 2) * bundleMass x U r) := by
        apply Finset.sum_le_sum
        intro r hr
        exact hrow r hr
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
  have htotal :
      (∑ r ∈ S, crossValue w x r r) ≤
        (S.card : ℝ) * (3 / 4 + θ / 2 + e / 2) := by
    nlinarith
  have h := identicalGroup_ownValue_le w x e
    (3 / 4 + θ / 2 + e / 2) hEF S hS i hrows htotal
  linarith

end FairDivision.FE.Hardness
