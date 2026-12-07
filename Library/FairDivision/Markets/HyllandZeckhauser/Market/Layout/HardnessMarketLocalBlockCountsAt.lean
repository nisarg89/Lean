import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalBlockLengths
import Mathlib.Tactic

/-!
# Local descriptor block lengths at a graph vertex

The degree-based prefix preprocessor stores exactly the number of
buyer and listed-good descriptors written by the five scratch passes.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

theorem buyerLocalWords_at_eq_kindLength :
    (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
      (s.buyerBlockKindWords G v).length := by
  have hLeft : v.val < (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G)).length := by
    simpa only [s.buyerLocalWords_length] using v.isLt
  rw [← List.getD_eq_getElem _ 0 hLeft, s.buyerLocalWords_eq_kindBlockLengths G]
  have hRight : v.val < ((s.buyerKindBlocks G).map List.length).length := by
    simpa only [List.length_map, s.buyerKindBlocks_length G] using v.isLt
  rw [List.getD_eq_getElem _ 0 hRight]
  simp only [buyerKindBlocks, List.getElem_map, List.getElem_finRange]
  congr 2 <;> exact Fin.ext rfl

theorem buyerLocalWords_at_eq_ownerLength :
    (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
      (s.buyerBlockOwnerWords G v).length := by
  simpa [buyerBlockKindWords, buyerBlockOwnerWords] using
    s.buyerLocalWords_at_eq_kindLength G v

theorem buyerLocalWords_at_eq_targetLength :
    (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
      (s.buyerBlockTargetWords G v).length := by
  simpa [buyerBlockKindWords, buyerBlockTargetWords] using
    s.buyerLocalWords_at_eq_kindLength G v

theorem goodLocalWords_at_eq_kindLength :
    (s.goodLocalWords (n := n) (graphOutDegreeWords G))[v.val]'(by simpa [s.goodLocalWords_length]
          using v.isLt) =
      (s.goodBlockKindWords G v).length := by
  have hLeft : v.val < (s.goodLocalWords (n := n) (graphOutDegreeWords G)).length := by
    simpa only [s.goodLocalWords_length] using v.isLt
  rw [← List.getD_eq_getElem _ 0 hLeft, s.goodLocalWords_eq_kindBlockLengths G]
  have hRight : v.val < ((s.goodKindBlocks G).map List.length).length := by
    simpa only [List.length_map, s.goodKindBlocks_length G] using v.isLt
  rw [List.getD_eq_getElem _ 0 hRight]
  simp only [goodKindBlocks, List.getElem_map, List.getElem_finRange]
  congr 2 <;> exact Fin.ext rfl

theorem goodLocalWords_at_eq_ownerLength :
    (s.goodLocalWords (n := n) (graphOutDegreeWords G))[v.val]'(by simpa [s.goodLocalWords_length]
          using v.isLt) =
      (s.goodBlockOwnerWords G v).length := by
  simpa [goodBlockKindWords, goodBlockOwnerWords] using
    s.goodLocalWords_at_eq_kindLength G v

end ThresholdMarketScale
end FairDivision.FE.Hardness
