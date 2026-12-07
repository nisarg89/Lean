import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalBlockLengths
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorSegment
import Mathlib.Tactic

/-!
# The balancing-good suffix of the two short descriptor fields

After every listed-good vertex block, the remaining market columns
are zero-valued balancing goods. Their role code is five and their
absent-owner sentinel is `n`. This source identifies the exact tail
interval for the constant RAM block writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketBlockPrefixWords
open MarketBlockPrefixLength
open MarketDescriptorSegment

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem listedGoodKindBlocks_length :
    ((s.goodKindBlocks G).flatten).length =
      s.totalListedGoods G := by
  have h := s.goodLocalWords_total G
  rw [s.goodLocalWords_eq_kindBlockLengths G] at h
  rw [prefixSum_eq_take_sum _ _
    (by simp [s.goodKindBlocks_length G])] at h
  rw [List.take_of_length_le (by simp [s.goodKindBlocks_length G])] at h
  simpa only [List.length_flatten] using h

theorem listedGoodOwnerBlocks_length :
    ((s.goodOwnerBlocks G).flatten).length =
      s.totalListedGoods G := by
  rw [List.length_flatten,
    s.goodOwnerBlocks_lengths G,
    ← List.length_flatten]
  exact s.listedGoodKindBlocks_length G

include hG in
theorem goodKindBlocksWords_length :
    (s.goodKindBlocksWords G).length =
      s.marketSize G := by
  rw [goodKindBlocksWords, List.length_append,
    List.length_replicate,
    s.listedGoodKindBlocks_length G]
  exact s.listedGoods_add_balancing_eq_buyers G hG

include hG in
theorem goodOwnerBlocksWords_length :
    (s.goodOwnerBlocksWords G).length =
      s.marketSize G := by
  rw [goodOwnerBlocksWords, List.length_append,
    List.length_replicate,
    s.listedGoodOwnerBlocks_length G]
  exact s.listedGoods_add_balancing_eq_buyers G hG

include hG in
theorem goodKindBalancingTail_at
    (i : ℕ)
    (hstart : s.totalListedGoods G ≤ i)
    (hfinish : i < s.marketSize G) :
    (s.goodKindBlocksWords G)[i]'(by
      simpa [s.goodKindBlocksWords_length G hG]
        using hfinish) = 5 := by
  have hfinal : i <
      ((s.goodKindBlocks G).flatten).length +
        s.balancingGoodsCount G := by
    rw [s.listedGoodKindBlocks_length G,
      s.listedGoods_add_balancing_eq_buyers G hG]
    exact hfinish
  simpa [goodKindBlocksWords,
    s.listedGoodKindBlocks_length G]
    using getElem_append_replicate_append
      (s.goodKindBlocks G).flatten ([] : List ℕ)
      (s.balancingGoodsCount G) i 5
      (by simpa [s.listedGoodKindBlocks_length G]
        using hstart)
      hfinal

include hG in
theorem goodOwnerBalancingTail_at
    (i : ℕ)
    (hstart : s.totalListedGoods G ≤ i)
    (hfinish : i < s.marketSize G) :
    (s.goodOwnerBlocksWords G)[i]'(by
      simpa [s.goodOwnerBlocksWords_length G hG]
        using hfinish) = n := by
  have hfinal : i <
      ((s.goodOwnerBlocks G).flatten).length +
        s.balancingGoodsCount G := by
    rw [s.listedGoodOwnerBlocks_length G,
      s.listedGoods_add_balancing_eq_buyers G hG]
    exact hfinish
  simpa [goodOwnerBlocksWords,
    s.listedGoodOwnerBlocks_length G]
    using getElem_append_replicate_append
      (s.goodOwnerBlocks G).flatten ([] : List ℕ)
      (s.balancingGoodsCount G) i n
      (by simpa [s.listedGoodOwnerBlocks_length G]
        using hstart)
      hfinal

end ThresholdMarketScale
end FairDivision.FE.Hardness
