import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketRectangularWordIndex
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericDescriptorWords
import Mathlib.Tactic

/-!
# Flat FE market descriptor arrays as quotient/remainder reads

The five arrays consumed by the fixed market tag decision tree are the
row-major expansion of the shorter buyer and good arrays.  The
expansion loop therefore needs only division and remainder by the
market size, followed by one source-array read.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketRectangularWordIndex

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

private theorem flatMap_const_eq_replicate_flatten
    {α β : Type*} (xs : List α) (ys : List β) :
    xs.flatMap (fun _ => ys) =
      (List.replicate xs.length ys).flatten := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih, List.replicate_succ]

/-- Buyer fields repeat once for every good column. -/
theorem flatBuyerKindWords_eq_rowWords :
    s.flatBuyerKindWords G hG =
      rowWords (s.buyerKindWords G)
        (s.marketSize G) := by
  rw [s.flatBuyerKindWords_eq_outer G hG]
  simp [rowWords, buyerKindWords,
    List.flatMap_map, List.map_const,
    s.goodDescriptorTable_length G hG]

theorem flatBuyerOwnerWords_eq_rowWords :
    s.flatBuyerOwnerWords G hG =
      rowWords (s.buyerOwnerWords G)
        (s.marketSize G) := by
  rw [s.flatBuyerOwnerWords_eq_outer G hG]
  simp [rowWords, buyerOwnerWords,
    List.flatMap_map, List.map_const,
    s.goodDescriptorTable_length G hG]

theorem flatBuyerTargetWords_eq_rowWords :
    s.flatBuyerTargetWords G hG =
      rowWords (s.buyerTargetWords G)
        (s.marketSize G) := by
  rw [s.flatBuyerTargetWords_eq_outer G hG]
  simp [rowWords, buyerTargetWords,
    List.flatMap_map, List.map_const,
    s.goodDescriptorTable_length G hG]

/-- Good fields repeat as a whole once for every buyer row. -/
theorem flatGoodKindWords_eq_columnWords :
    s.flatGoodKindWords G hG =
      columnWords (s.marketSize G)
        (s.goodKindWords G hG) := by
  rw [s.flatGoodKindWords_eq_outer G hG]
  rw [flatMap_const_eq_replicate_flatten]
  simpa [columnWords,
    s.buyerDescriptorTable_length G]

theorem flatGoodOwnerWords_eq_columnWords :
    s.flatGoodOwnerWords G hG =
      columnWords (s.marketSize G)
        (s.goodOwnerWords G hG) := by
  rw [s.flatGoodOwnerWords_eq_outer G hG]
  rw [flatMap_const_eq_replicate_flatten]
  simpa [columnWords,
    s.buyerDescriptorTable_length G]

/-- The actual five-cell reader addresses at a flat position. -/
theorem flatBuyerKind_getD
    (i : Fin (s.marketSize G * s.marketSize G)) :
    (s.flatBuyerKindWords G hG).getD i.val 0 =
      (s.buyerKindWords G).getD
        (i.val / s.marketSize G) 0 := by
  rw [s.flatBuyerKindWords_eq_rowWords G hG]
  exact rowWords_getD _ _ _
    (by simpa [s.buyerKindWords_length G] using i.isLt)

theorem flatBuyerOwner_getD
    (i : Fin (s.marketSize G * s.marketSize G)) :
    (s.flatBuyerOwnerWords G hG).getD i.val 0 =
      (s.buyerOwnerWords G).getD
        (i.val / s.marketSize G) 0 := by
  rw [s.flatBuyerOwnerWords_eq_rowWords G hG]
  exact rowWords_getD _ _ _
    (by simpa [s.buyerOwnerWords_length G] using i.isLt)

theorem flatBuyerTarget_getD
    (i : Fin (s.marketSize G * s.marketSize G)) :
    (s.flatBuyerTargetWords G hG).getD i.val 0 =
      (s.buyerTargetWords G).getD
        (i.val / s.marketSize G) 0 := by
  rw [s.flatBuyerTargetWords_eq_rowWords G hG]
  exact rowWords_getD _ _ _
    (by simpa [s.buyerTargetWords_length G] using i.isLt)

theorem flatGoodKind_getD
    (i : Fin (s.marketSize G * s.marketSize G)) :
    (s.flatGoodKindWords G hG).getD i.val 0 =
      (s.goodKindWords G hG).getD
        (i.val % s.marketSize G) 0 := by
  rw [s.flatGoodKindWords_eq_columnWords G hG]
  simpa only [s.goodKindWords_length G hG] using
    columnWords_getD (s.marketSize G) (s.goodKindWords G hG) i.val
      (by simpa only [s.goodKindWords_length G hG] using i.isLt)

theorem flatGoodOwner_getD
    (i : Fin (s.marketSize G * s.marketSize G)) :
    (s.flatGoodOwnerWords G hG).getD i.val 0 =
      (s.goodOwnerWords G hG).getD
        (i.val % s.marketSize G) 0 := by
  rw [s.flatGoodOwnerWords_eq_columnWords G hG]
  simpa only [s.goodOwnerWords_length G hG] using
    columnWords_getD (s.marketSize G) (s.goodOwnerWords G hG) i.val
      (by simpa only [s.goodOwnerWords_length G hG] using i.isLt)

end ThresholdMarketScale
end FairDivision.FE.Hardness
