import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalDescriptorBlocks
import Mathlib.Tactic

/-!
# The five global descriptor fields have the required block slices

At source vertex `v`, each local field is the next slice of its
global field array. The balancing-good tail occurs after all listed
good blocks, so it cannot affect any local copy.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketSegmentCopyStepRAM
open MarketBlockFlattenSegments

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

theorem TargetSegment.append_right
    (target «local» tail : List ℕ) (base : ℕ)
    (h : TargetSegment target «local» base) :
    TargetSegment (target ++ tail) «local» base := by
  refine ⟨by simpa only [List.length_append] using h.1.trans (Nat.le_add_right target.length tail.length), ?_⟩
  intro j hj hglobal
  have htarget : base + j < target.length := by
    have hle := h.1
    omega
  rw [List.getElem_append_left htarget]
  exact h.2 j hj htarget

theorem buyerKindGlobal_segment (v : Fin n) :
    TargetSegment (s.buyerKindBlocksWords G)
      (s.buyerBlockKindWords G v)
      (blockPrefix (s.buyerKindBlocks G) v.val).length := by
  let i : Fin (s.buyerKindBlocks G).length :=
    ⟨v.val, by simpa [s.buyerKindBlocks_length G]
      using v.isLt⟩
  have h := targetSegment_flatten
    (s.buyerKindBlocks G) i
  simpa [i, buyerKindBlocksWords, buyerKindBlocks]
    using h

theorem buyerOwnerGlobal_segment (v : Fin n) :
    TargetSegment (s.buyerOwnerBlocksWords G)
      (s.buyerBlockOwnerWords G v)
      (blockPrefix (s.buyerOwnerBlocks G) v.val).length := by
  let i : Fin (s.buyerOwnerBlocks G).length :=
    ⟨v.val, by simpa [s.buyerOwnerBlocks_length G]
      using v.isLt⟩
  have h := targetSegment_flatten
    (s.buyerOwnerBlocks G) i
  simpa [i, buyerOwnerBlocksWords, buyerOwnerBlocks]
    using h

theorem buyerTargetGlobal_segment (v : Fin n) :
    TargetSegment (s.buyerTargetBlocksWords G)
      (s.buyerBlockTargetWords G v)
      (blockPrefix (s.buyerTargetBlocks G) v.val).length := by
  let i : Fin (s.buyerTargetBlocks G).length :=
    ⟨v.val, by simpa [s.buyerTargetBlocks_length G]
      using v.isLt⟩
  have h := targetSegment_flatten
    (s.buyerTargetBlocks G) i
  simpa [i, buyerTargetBlocksWords, buyerTargetBlocks]
    using h

theorem goodKindGlobal_segment (v : Fin n) :
    TargetSegment (s.goodKindBlocksWords G)
      (s.goodBlockKindWords G v)
      (blockPrefix (s.goodKindBlocks G) v.val).length := by
  let i : Fin (s.goodKindBlocks G).length :=
    ⟨v.val, by simpa [s.goodKindBlocks_length G]
      using v.isLt⟩
  have h := targetSegment_flatten
    (s.goodKindBlocks G) i
  simpa [i, goodKindBlocksWords, goodKindBlocks] using
    (TargetSegment.append_right
      (s.goodKindBlocks G).flatten
      (s.goodKindBlocks G)[i.val]
      (List.replicate (s.balancingGoodsCount G) 5)
      (blockPrefix (s.goodKindBlocks G) i.val).length h)

theorem goodOwnerGlobal_segment (v : Fin n) :
    TargetSegment (s.goodOwnerBlocksWords G)
      (s.goodBlockOwnerWords G v)
      (blockPrefix (s.goodOwnerBlocks G) v.val).length := by
  let i : Fin (s.goodOwnerBlocks G).length :=
    ⟨v.val, by simpa [s.goodOwnerBlocks_length G]
      using v.isLt⟩
  have h := targetSegment_flatten
    (s.goodOwnerBlocks G) i
  simpa [i, goodOwnerBlocksWords, goodOwnerBlocks] using
    (TargetSegment.append_right
      (s.goodOwnerBlocks G).flatten
      (s.goodOwnerBlocks G)[i.val]
      (List.replicate (s.balancingGoodsCount G) n)
      (blockPrefix (s.goodOwnerBlocks G) i.val).length h)

end ThresholdMarketScale
end FairDivision.FE.Hardness
