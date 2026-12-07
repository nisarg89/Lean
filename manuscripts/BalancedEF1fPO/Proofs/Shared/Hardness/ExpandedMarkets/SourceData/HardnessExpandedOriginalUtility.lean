import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSourceClassPromises
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedUtilityGap

/-!
# Uniform utility bound for every original copy

The four finite source classes now feed the explicit expanded-market
utility bounds. This removes the abstract `horiginal` premise of the
global utility-gap theorem, replacing it with the source construction's
stated finite class and supply promises.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every original copy satisfies the manuscript's
`11/12+θ+4e` estimate when the restricted-HZ source market has the
reference, floor, lower-link, and upper/wire class promises. -/
theorem expandedOriginal_ownValue_bound_of_sourceClasses {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (e θ : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hk : 0 < k) (hθ : 0 ≤ θ) (he : 0 ≤ e)
    (hratio : (universalGoodCount n k d : ℝ) ≤ (n * k : ℝ) * θ)
    (hclasses : SourceClassCovered u)
    (i : Fin n) (c : Fin k) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, c))))
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, c)))) ≤
        11 / 12 + θ + 4 * e := by
  rcases hclasses i with href | hclassI | hclassII | hclassIII
  · obtain ⟨S, G, hi, hrows, hGsupply⟩ := href
    have hS : S.Nonempty := ⟨i, hi⟩
    have hb := expandedSourceReferenceGroup_crossValue_bound
      u x e θ hx hEF S G hS hk hrows hGsupply hratio
      i hi c (expandedAgentCode n k T (Sum.inl (Sum.inl (i, c))))
    linarith
  · obtain ⟨C, Sref, G, L, hi, hSref, hrows, hdom,
      hanchor, hGsupply, hLsupply⟩ := hclassI
    obtain ⟨b, hb⟩ := hSref
    have hSref' : Sref.Nonempty := ⟨b, hb⟩
    have hbound := expandedClassI_ownValue_bound
      u x e θ hx hEF hk C Sref G L i b hi hb hrows hdom
      hSref' hanchor hGsupply hLsupply hratio c
    linarith
  · obtain ⟨b, hdom, hclassI⟩ := hclassII
    obtain ⟨C, Sref, G, L, hbC, hSref, hrows, hbaseDom,
      hanchor, hGsupply, hLsupply⟩ := hclassI
    obtain ⟨r, hr⟩ := hSref
    have hSref' : Sref.Nonempty := ⟨r, hr⟩
    have hbase := expandedClassI_ownValue_bound
      u x e θ hx hEF hk C Sref G L b r hbC hr hrows hbaseDom
      hSref' hanchor hGsupply hLsupply hratio c
    exact expandedClassII_ownValue_bound u x e θ hx hEF
      i b c c hdom hbase
  · obtain ⟨C, H, hi, hrows, hhigh, hsupply⟩ := hclassIII
    have hbound := expandedClassIII_ownValue_bound
      u x e θ hx hEF hk hθ he C H i hi hrows hhigh
      hsupply hratio c
    linarith

/-- The actual expanded market has the manuscript's uniform gap below
one, with all original-copy bounds derived from the finite source
class promises rather than supplied as a separate hypothesis. -/
theorem expandedUtilityGap_of_sourceClasses {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (e θ : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hn : 0 < n) (hk : 0 < k)
    (hθ0 : 0 ≤ θ) (he0 : 0 ≤ e)
    (hratio : (universalGoodCount n k d : ℝ) ≤ (n * k : ℝ) * θ)
    (hθ : θ ≤ 1 / 1200) (he : e ≤ 1 / 1200)
    (hclasses : SourceClassCovered u)
    (a : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x a a ≤
      1 - 1 / 24 := by
  exact expandedUtilityGap_of_originalBounds u x e θ hx hEF hsource
    hn hk hratio hθ he
    (fun i c => expandedOriginal_ownValue_bound_of_sourceClasses
      u x e θ hx hEF hk hθ0 he0 hratio hclasses i c) a

end FairDivision.FE.Hardness
