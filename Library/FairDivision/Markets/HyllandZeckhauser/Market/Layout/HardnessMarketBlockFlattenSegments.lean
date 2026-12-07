import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSegmentLayout
import Mathlib.Tactic

/-!
# Every local descriptor block is a consecutive global segment

This list theorem is the indexing bridge for the global market writer.
It is independent of the market roles: the buyer and good fields both
use the same graph-vertex flattening order.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketBlockFlattenSegments

open MarketSegmentCopyStepRAM

def blockPrefix (blocks : List (List ℕ)) (i : ℕ) :
    List ℕ :=
  (blocks.take i).flatten

def blockSuffix (blocks : List (List ℕ)) (i : ℕ) :
    List ℕ :=
  (blocks.drop (i + 1)).flatten

theorem flatten_split_at
    (blocks : List (List ℕ))
    (i : Fin blocks.length) :
    blocks.flatten =
      blockPrefix blocks i.val ++
      blocks[i.val] ++
      blockSuffix blocks i.val := by
  induction blocks with
  | nil => exact Fin.elim0 i
  | cons head tail ih =>
      cases i using Fin.cases with
      | zero =>
          simp [blockPrefix, blockSuffix]
      | succ j =>
          have htail := ih j
          simpa [blockPrefix, blockSuffix,
            List.flatten_cons, List.append_assoc]
            using congrArg (fun xs => head ++ xs) htail

theorem targetSegment_flatten
    (blocks : List (List ℕ))
    (i : Fin blocks.length) :
    TargetSegment blocks.flatten blocks[i.val]
      (blockPrefix blocks i.val).length := by
  rw [flatten_split_at blocks i]
  exact MarketSegmentLayout.targetSegment_append
    (blockPrefix blocks i.val)
    blocks[i.val]
    (blockSuffix blocks i.val)

theorem blockPrefix_next
    (blocks : List (List ℕ))
    (i : Fin blocks.length) :
    (blockPrefix blocks i.val).length +
      blocks[i.val].length =
      (blockPrefix blocks (i.val + 1)).length := by
  have htake : blocks.take (i.val + 1) =
      blocks.take i.val ++ [blocks[i.val]] := by
    have hsplit := List.take_append_drop i.val
      (blocks.take (i.val + 1))
    have hfirst : (blocks.take (i.val + 1)).take i.val =
        blocks.take i.val := by
      simp [List.take_take, Nat.min_eq_left]
    rw [hfirst,
      List.drop_take_succ_eq_cons_getElem blocks
        i.val i.isLt] at hsplit
    exact hsplit.symm
  unfold blockPrefix
  rw [htake,List.flatten_append,List.length_append]
  simp

end MarketBlockFlattenSegments
end FairDivision.FE.Hardness
