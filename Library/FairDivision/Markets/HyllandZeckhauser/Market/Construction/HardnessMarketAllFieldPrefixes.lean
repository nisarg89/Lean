import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalBlockLengths
import Mathlib.Tactic

/-!
# One numeric prefix addresses every descriptor field

All three buyer fields have identical local block lengths, as do both
listed-good fields. The two RAM-computed prefix arrays therefore
address each corresponding global field without a second scan.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketBlockPrefixWords
open MarketBlockPrefixLength
open MarketBlockFlattenSegments

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

theorem buyerOwnerGlobalPrefix_eq_numeric
    (v : Fin n) :
    prefixSum
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      v.val =
      (blockPrefix (s.buyerOwnerBlocks G) v.val).length := by
  rw [s.buyerLocalWords_eq_kindBlockLengths G,
    ← s.buyerOwnerBlocks_lengths G]
  exact prefixSum_block_lengths
    (s.buyerOwnerBlocks G) v.val
    (by simpa [s.buyerOwnerBlocks_length G]
      using Nat.le_of_lt v.isLt)

theorem buyerTargetGlobalPrefix_eq_numeric
    (v : Fin n) :
    prefixSum
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      v.val =
      (blockPrefix (s.buyerTargetBlocks G) v.val).length := by
  rw [s.buyerLocalWords_eq_kindBlockLengths G,
    ← s.buyerTargetBlocks_lengths G]
  exact prefixSum_block_lengths
    (s.buyerTargetBlocks G) v.val
    (by simpa [s.buyerTargetBlocks_length G]
      using Nat.le_of_lt v.isLt)

theorem goodOwnerGlobalPrefix_eq_numeric
    (v : Fin n) :
    prefixSum
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))
      v.val =
      (blockPrefix (s.goodOwnerBlocks G) v.val).length := by
  rw [s.goodLocalWords_eq_kindBlockLengths G,
    ← s.goodOwnerBlocks_lengths G]
  exact prefixSum_block_lengths
    (s.goodOwnerBlocks G) v.val
    (by simpa [s.goodOwnerBlocks_length G]
      using Nat.le_of_lt v.isLt)

end ThresholdMarketScale
end FairDivision.FE.Hardness
