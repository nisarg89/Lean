import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockFlattenSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerKindGroupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerOwnersRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodKindGroupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodOwnersRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericDescriptorWords
import Mathlib.Tactic

/-!
# Global market descriptor fields as vertex-block concatenations

The costed writer visits graph vertices in increasing order. Each
vertex contributes one local block to each buyer and listed-good
field. The balancing goods form the final constant tail. This source
states the exact word lists at the writer boundary; the remaining
finite-index refinement identifies the block concatenations with the
semantic descriptor tables.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def buyerKindBlocks : List (List ℕ) :=
  (List.finRange n).map (s.buyerBlockKindWords G)

def buyerOwnerBlocks : List (List ℕ) :=
  (List.finRange n).map (s.buyerBlockOwnerWords G)

def buyerTargetBlocks : List (List ℕ) :=
  (List.finRange n).map (s.buyerBlockTargetWords G)

def goodKindBlocks : List (List ℕ) :=
  (List.finRange n).map (s.goodBlockKindWords G)

def goodOwnerBlocks : List (List ℕ) :=
  (List.finRange n).map (s.goodBlockOwnerWords G)

def buyerKindBlocksWords : List ℕ :=
  (s.buyerKindBlocks G).flatten

def buyerOwnerBlocksWords : List ℕ :=
  (s.buyerOwnerBlocks G).flatten

def buyerTargetBlocksWords : List ℕ :=
  (s.buyerTargetBlocks G).flatten

def goodKindBlocksWords : List ℕ :=
  (s.goodKindBlocks G).flatten ++
    List.replicate (s.balancingGoodsCount G) 5

def goodOwnerBlocksWords : List ℕ :=
  (s.goodOwnerBlocks G).flatten ++
    List.replicate (s.balancingGoodsCount G) n

theorem buyerKindBlocks_length :
    (s.buyerKindBlocks G).length = n := by
  simp [buyerKindBlocks]

theorem buyerOwnerBlocks_length :
    (s.buyerOwnerBlocks G).length = n := by
  simp [buyerOwnerBlocks]

theorem buyerTargetBlocks_length :
    (s.buyerTargetBlocks G).length = n := by
  simp [buyerTargetBlocks]

theorem goodKindBlocks_length :
    (s.goodKindBlocks G).length = n := by
  simp [goodKindBlocks]

theorem goodOwnerBlocks_length :
    (s.goodOwnerBlocks G).length = n := by
  simp [goodOwnerBlocks]

theorem buyerKindBlocksWords_eq_descriptors :
    s.buyerKindBlocksWords G =
      (s.buyerDescriptorsByBlocks G).map (·.kind) := by
  simp [buyerKindBlocksWords, buyerKindBlocks,
    buyerBlockKindWords, buyerDescriptorsByBlocks,
    List.map_flatMap, List.map_map, Function.comp_def] <;> rfl

theorem buyerOwnerBlocksWords_eq_descriptors :
    s.buyerOwnerBlocksWords G =
      (s.buyerDescriptorsByBlocks G).map
        (fun b => b.owner.val) := by
  simp [buyerOwnerBlocksWords, buyerOwnerBlocks,
    buyerBlockOwnerWords, buyerDescriptorsByBlocks,
    List.map_flatMap, List.map_map, Function.comp_def] <;> rfl

theorem buyerTargetBlocksWords_eq_descriptors :
    s.buyerTargetBlocksWords G =
      (s.buyerDescriptorsByBlocks G).map
        (fun b => b.target.val) := by
  simp [buyerTargetBlocksWords, buyerTargetBlocks,
    buyerBlockTargetWords, buyerDescriptorsByBlocks,
    List.map_flatMap, List.map_map, Function.comp_def] <;> rfl

theorem goodKindBlocksWords_eq_descriptors :
    s.goodKindBlocksWords G =
      (s.goodDescriptorsByBlocks G).map (·.kind) := by
  simp [goodKindBlocksWords, goodKindBlocks,
    goodBlockKindWords, goodDescriptorsByBlocks,
    List.map_flatMap, List.map_map, Function.comp_def] <;> rfl

theorem goodOwnerBlocksWords_eq_descriptors :
    s.goodOwnerBlocksWords G =
      (s.goodDescriptorsByBlocks G).map
        (fun g => MarketNumericDecision.goodOwnerWord g.owner) := by
  simp [goodOwnerBlocksWords, goodOwnerBlocks,
    goodBlockOwnerWords, goodDescriptorsByBlocks,
    MarketNumericDecision.goodOwnerWord,
    List.map_flatMap, List.map_map, Function.comp_def] <;> rfl

theorem buyerKindBlocksWords_eq_semantic
    (hblocks : s.buyerDescriptorTable G =
      s.buyerDescriptorsByBlocks G) :
    s.buyerKindBlocksWords G = s.buyerKindWords G := by
  rw [s.buyerKindBlocksWords_eq_descriptors G,
    buyerKindWords, hblocks]

theorem buyerOwnerBlocksWords_eq_semantic
    (hblocks : s.buyerDescriptorTable G =
      s.buyerDescriptorsByBlocks G) :
    s.buyerOwnerBlocksWords G = s.buyerOwnerWords G := by
  rw [s.buyerOwnerBlocksWords_eq_descriptors G,
    buyerOwnerWords, hblocks]

theorem buyerTargetBlocksWords_eq_semantic
    (hblocks : s.buyerDescriptorTable G =
      s.buyerDescriptorsByBlocks G) :
    s.buyerTargetBlocksWords G = s.buyerTargetWords G := by
  rw [s.buyerTargetBlocksWords_eq_descriptors G,
    buyerTargetWords, hblocks]

theorem goodKindBlocksWords_eq_semantic
    (hblocks : s.goodDescriptorTable G hG =
      s.goodDescriptorsByBlocks G) :
    s.goodKindBlocksWords G = s.goodKindWords G hG := by
  rw [s.goodKindBlocksWords_eq_descriptors G,
    goodKindWords, hblocks]

theorem goodOwnerBlocksWords_eq_semantic
    (hblocks : s.goodDescriptorTable G hG =
      s.goodDescriptorsByBlocks G) :
    s.goodOwnerBlocksWords G = s.goodOwnerWords G hG := by
  rw [s.goodOwnerBlocksWords_eq_descriptors G,
    goodOwnerWords, hblocks]

end ThresholdMarketScale
end FairDivision.FE.Hardness
