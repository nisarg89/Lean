import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassTransport
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNamedUtility
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassBounds

/-!
# Floor-buyer class (i) in the three-value threshold source market

The floor population has identical utility rows, a named reference-anchor
group with at most two-thirds supply, and fewer than one quarter as many
low-plus-middle goods as floor buyers.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Every floor buyer satisfies the FE class-(i) source promise. -/
theorem floorBuyer_sourceClassI (hG : G.IsAdmissible)
    (v : Fin n) (a : Fin (s.floorBuyers (G.outNeighbors v).card)) :
    SourceClassI (s.marketValueFin G hG)
      ((s.buyerEquivFin G)
        (⟨v, .inr (.inr (.inl a))⟩ : s.ListedBuyer G)) := by
  classical
  apply s.sourceClassI_of_typed G hG
    (s.floorBuyerSet G v) (s.floorAnchorSet G v)
    (s.floorReferenceGoodSet G v) (s.lowMiddleGoodSet G v)
    ⟨v, .inr (.inr (.inl a))⟩
  · unfold floorBuyerSet
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · apply Finset.card_pos.mp
    rw [s.floorAnchorSet_card G v]
    exact s.floorAnchors_pos (G.outNeighbors v).card
  · intro r hr g
    obtain ⟨b, _, hbr⟩ := Finset.mem_image.mp hr
    subst r
    exact s.floorUtility_eq G v b a g
  · intro g
    have hu := s.floorUtility_le_namedIndicators G v a g
    by_cases href : g ∈ s.floorReferenceGoodSet G v
    · by_cases hl : g ∈ s.lowMiddleGoodSet G v <;>
        simp [href, hl] at hu ⊢ <;> exact_mod_cast hu
    · by_cases hl : g ∈ s.lowMiddleGoodSet G v <;>
        simp [href, hl] at hu ⊢ <;> exact_mod_cast hu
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
  · have hn := s.four_targetSupply_lt_floorBuyers
      (G.outNeighbors v).card (hG.2.2 v).1
    rw [s.lowMiddleGoodSet_card G v, s.floorBuyerSet_card G v]
    have hn' : (4 : ℝ) *
        ((s.lowGoods (G.outNeighbors v).card : ℝ) +
          (s.middleGoods (G.outNeighbors v).card : ℝ)) <
        (s.floorBuyers (G.outNeighbors v).card : ℝ) := by
      exact_mod_cast hn
    simp only [Nat.cast_add]
    linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
