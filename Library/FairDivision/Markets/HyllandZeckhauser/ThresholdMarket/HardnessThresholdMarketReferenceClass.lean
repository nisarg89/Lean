import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassTransport
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNamedUtility

/-!
# Reference-anchor source classes in the three-value threshold market

Both reference-anchor populations of the Panageas construction value exactly
their named reference goods. Their integer supply bounds transfer to the
FE paper's `SourceReferenceClass` after square-market reindexing.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Every floor-reference anchor satisfies the FE source reference promise. -/
theorem floorAnchor_sourceReferenceClass (hG : G.IsAdmissible)
    (v : Fin n) (a : Fin (s.floorAnchors (G.outNeighbors v).card)) :
    SourceReferenceClass (s.marketValueFin G hG)
      ((s.buyerEquivFin G)
        (⟨v, .inr (.inr (.inr (.inr (.inl a))))⟩ : s.ListedBuyer G)) := by
  classical
  apply s.sourceReferenceClass_of_typed G hG
    (s.floorAnchorSet G v) (s.floorReferenceGoodSet G v)
    ⟨v, .inr (.inr (.inr (.inr (.inl a))))⟩
  · unfold floorAnchorSet
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · intro r hr g
    obtain ⟨b, _, hbr⟩ := Finset.mem_image.mp hr
    subst r
    have hu := s.floorAnchorUtility_namedIndicator G v b g
    by_cases hg : g ∈ s.floorReferenceGoodSet G v <;>
      simp [hg] at hu ⊢ <;> exact_mod_cast hu
  · have hn := s.floorReferenceGoods_three_le_two_anchors
      (G.outNeighbors v).card
    rw [s.floorReferenceGoodSet_card G v, s.floorAnchorSet_card G v]
    have hn' : (3 : ℝ) *
        (s.floorReferenceGoods (G.outNeighbors v).card : ℝ) ≤
        2 * (s.floorAnchors (G.outNeighbors v).card : ℝ) := by
      exact_mod_cast hn
    linarith

/-- Every upper-reference anchor satisfies the same FE reference promise. -/
theorem upperAnchor_sourceReferenceClass (hG : G.IsAdmissible)
    (v : Fin n) (a : Fin (s.upperAnchors (G.outNeighbors v).card)) :
    SourceReferenceClass (s.marketValueFin G hG)
      ((s.buyerEquivFin G)
        (⟨v, .inr (.inr (.inr (.inr (.inr a))))⟩ : s.ListedBuyer G)) := by
  classical
  apply s.sourceReferenceClass_of_typed G hG
    (s.upperAnchorSet G v) (s.upperReferenceGoodSet G v)
    ⟨v, .inr (.inr (.inr (.inr (.inr a))))⟩
  · unfold upperAnchorSet
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · intro r hr g
    obtain ⟨b, _, hbr⟩ := Finset.mem_image.mp hr
    subst r
    have hu := s.upperAnchorUtility_namedIndicator G v b g
    by_cases hg : g ∈ s.upperReferenceGoodSet G v <;>
      simp [hg] at hu ⊢ <;> exact_mod_cast hu
  · have hn := s.upperReferenceGoods_three_le_two_anchors
      (G.outNeighbors v).card
    rw [s.upperReferenceGoodSet_card G v, s.upperAnchorSet_card G v]
    have hn' : (3 : ℝ) *
        (s.upperReferenceGoods (G.outNeighbors v).card : ℝ) ≤
        2 * (s.upperAnchors (G.outNeighbors v).card : ℝ) := by
      exact_mod_cast hn
    linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
