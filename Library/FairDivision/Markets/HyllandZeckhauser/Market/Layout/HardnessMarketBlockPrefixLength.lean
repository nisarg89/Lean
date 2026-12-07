import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockFlattenSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixWords
import Mathlib.Tactic

/-!
# Numeric market prefixes equal flattened block offsets

The RAM prefix scan sums local buyer or good populations. The global
descriptor writer uses the length of the preceding concatenated
blocks. These are the same natural number, so the loaded segment base
addresses the next block exactly.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketBlockPrefixLength

open MarketBlockPrefixWords
open MarketBlockFlattenSegments

theorem prefixSum_eq_take_sum
    (counts : List ℕ) (i : ℕ)
    (hi : i ≤ counts.length) :
    prefixSum counts i = (counts.take i).sum := by
  induction i with
  | zero => simp [prefixSum_zero]
  | succ i ih =>
      have hlt : i < counts.length := by omega
      rw [prefixSum_succ, ih (by omega),
        List.getD_eq_getElem _ _ hlt]
      exact (List.sum_take_succ counts i hlt).symm

theorem prefixSum_block_lengths
    (blocks : List (List ℕ)) (i : ℕ)
    (hi : i ≤ blocks.length) :
    prefixSum (blocks.map List.length) i =
      (blockPrefix blocks i).length := by
  rw [prefixSum_eq_take_sum _ i (by simpa using hi)]
  simp [blockPrefix, List.length_flatten,
    List.map_take]

theorem prefixSum_block_lengths_at
    (blocks : List (List ℕ))
    (i : Fin blocks.length) :
    prefixSum (blocks.map List.length) i.val =
      (blockPrefix blocks i.val).length :=
  prefixSum_block_lengths blocks i.val
    (Nat.le_of_lt i.isLt)

end MarketBlockPrefixLength
end FairDivision.FE.Hardness
