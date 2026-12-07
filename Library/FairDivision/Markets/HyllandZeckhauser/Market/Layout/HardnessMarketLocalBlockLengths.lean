import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixLength
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalFieldSegments
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLocalWords
import Mathlib.Tactic

/-!
# Computed local populations are lengths of descriptor blocks

The degree-based buyer and listed-good populations loaded by the RAM
prefix scan are exactly the lengths of every corresponding descriptor
field block. Thus the same two prefix arrays address all five global
fields.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketBlockPrefixWords
open MarketBlockPrefixLength
open MarketBlockFlattenSegments

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

theorem buyerLocalWords_eq_kindBlockLengths :
    s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G) =
      (s.buyerKindBlocks G).map List.length := by
  apply List.ext_getElem
  · simp [s.buyerLocalWords_length,
      s.buyerKindBlocks_length G]
  · intro i hi hi'
    let v : Fin n :=
      ⟨i, by simpa [s.buyerLocalWords_length]
        using hi⟩
    simp only [buyerLocalWords, buyerKindBlocks, List.getElem_map,
      List.getElem_ofFn, List.getElem_finRange, buyerBlockKindWords, List.length_map]
    rw [s.buyerBlockDescriptors_length]
    change s.listedBuyersAt ((graphInDegreeWords G).getD v.val 0)
        ((graphOutDegreeWords G).getD v.val 0) =
      s.listedBuyersAt (G.inNeighbors v).card (G.outNeighbors v).card
    rw [graphInDegreeWords_getD G v, graphOutDegreeWords_getD G v]

theorem goodLocalWords_eq_kindBlockLengths :
    s.goodLocalWords (n := n) (graphOutDegreeWords G) =
      (s.goodKindBlocks G).map List.length := by
  apply List.ext_getElem
  · simp [s.goodLocalWords_length,
      s.goodKindBlocks_length G]
  · intro i hi hi'
    let v : Fin n :=
      ⟨i, by simpa [s.goodLocalWords_length]
        using hi⟩
    simp only [goodLocalWords, goodKindBlocks, List.getElem_map,
      List.getElem_ofFn, List.getElem_finRange, goodBlockKindWords, List.length_map,
      s.goodBlockDescriptors_length]
    change s.listedGoodsAt ((graphOutDegreeWords G).getD v.val 0) =
      s.listedGoodsAt (G.outNeighbors v).card
    rw [graphOutDegreeWords_getD G v]

theorem buyerOwnerBlocks_lengths :
    (s.buyerOwnerBlocks G).map List.length =
      (s.buyerKindBlocks G).map List.length := by
  simp [buyerOwnerBlocks, buyerKindBlocks,
    buyerBlockOwnerWords, buyerBlockKindWords]

theorem buyerTargetBlocks_lengths :
    (s.buyerTargetBlocks G).map List.length =
      (s.buyerKindBlocks G).map List.length := by
  simp [buyerTargetBlocks, buyerKindBlocks,
    buyerBlockTargetWords, buyerBlockKindWords]

theorem goodOwnerBlocks_lengths :
    (s.goodOwnerBlocks G).map List.length =
      (s.goodKindBlocks G).map List.length := by
  simp [goodOwnerBlocks, goodKindBlocks,
    goodBlockOwnerWords, goodBlockKindWords]

theorem buyerGlobalPrefix_eq_numeric
    (v : Fin n) :
    prefixSum
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      v.val =
      (blockPrefix (s.buyerKindBlocks G) v.val).length := by
  rw [s.buyerLocalWords_eq_kindBlockLengths G]
  exact prefixSum_block_lengths_at
    (s.buyerKindBlocks G)
    ⟨v.val, by simpa [s.buyerKindBlocks_length G]
      using v.isLt⟩

theorem goodGlobalPrefix_eq_numeric
    (v : Fin n) :
    prefixSum
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))
      v.val =
      (blockPrefix (s.goodKindBlocks G) v.val).length := by
  rw [s.goodLocalWords_eq_kindBlockLengths G]
  exact prefixSum_block_lengths_at
    (s.goodKindBlocks G)
    ⟨v.val, by simpa [s.goodKindBlocks_length G]
      using v.isLt⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
