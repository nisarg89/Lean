import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix

/-!
# Five flat descriptor arrays for the FE market selector

For each matrix cell, the source reduction stores the buyer and good
role codes and their vertex numbers. Flattening this data once lets the
fixed IMP+ producer use a single cursor in its inner loop. The sentinel
`n` encodes a balancing good's absent owner.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketNumericDecision

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- One buyer-good descriptor pair per output matrix cell. -/
def flatDescriptorPairs :
    List (BuyerTagDescriptor n × GoodTagDescriptor n) :=
  (s.buyerDescriptorTable G).flatMap (fun b =>
    (s.goodDescriptorTable G hG).map (fun g => (b, g)))

def flatBuyerKindWords : List ℕ :=
  (s.flatDescriptorPairs G hG).map (fun p => p.1.kind)

def flatBuyerOwnerWords : List ℕ :=
  (s.flatDescriptorPairs G hG).map (fun p => p.1.owner.val)

def flatBuyerTargetWords : List ℕ :=
  (s.flatDescriptorPairs G hG).map (fun p => p.1.target.val)

def flatGoodKindWords : List ℕ :=
  (s.flatDescriptorPairs G hG).map (fun p => p.2.kind)

def flatGoodOwnerWords : List ℕ :=
  (s.flatDescriptorPairs G hG).map
    (fun p => goodOwnerWord p.2.owner)

theorem flatDescriptorPairs_length :
    (s.flatDescriptorPairs G hG).length =
      s.marketSize G * s.marketSize G := by
  simp [flatDescriptorPairs, List.length_flatMap,
    s.buyerDescriptorTable_length G,
    s.goodDescriptorTable_length G hG]

theorem flatDescriptorPairs_tags :
    (s.flatDescriptorPairs G hG).map
      (fun p => numericMarketTag p.1 p.2) =
        s.descriptorProductTags G hG := by
  simp [flatDescriptorPairs, descriptorProductTags,
    List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

theorem flatDescriptorPairs_tags_eq_marketTagTable :
    (s.flatDescriptorPairs G hG).map
      (fun p => numericMarketTag p.1 p.2) =
        s.marketTagTable G hG := by
  rw [s.flatDescriptorPairs_tags G hG,
    s.descriptorProductTags_eq_marketTagTable G hG]

theorem flatDescriptorWords_lengths :
    (s.flatBuyerKindWords G hG).length =
        s.marketSize G * s.marketSize G ∧
    (s.flatBuyerOwnerWords G hG).length =
        s.marketSize G * s.marketSize G ∧
    (s.flatBuyerTargetWords G hG).length =
        s.marketSize G * s.marketSize G ∧
    (s.flatGoodKindWords G hG).length =
        s.marketSize G * s.marketSize G ∧
    (s.flatGoodOwnerWords G hG).length =
        s.marketSize G * s.marketSize G := by
  simp [flatBuyerKindWords, flatBuyerOwnerWords,
    flatBuyerTargetWords, flatGoodKindWords, flatGoodOwnerWords,
    s.flatDescriptorPairs_length G hG]

/-- Every cell's five flat entries satisfy the exact register contract
of the fixed six-role decision tree. -/
theorem flatDescriptorWords_at
    (i : Fin ((s.flatDescriptorPairs G hG).length)) :
    let p := (s.flatDescriptorPairs G hG)[i.val]
    (s.flatBuyerKindWords G hG)[i.val]'(by
      simpa [flatBuyerKindWords] using i.isLt) = p.1.kind ∧
    (s.flatBuyerOwnerWords G hG)[i.val]'(by
      simpa [flatBuyerOwnerWords] using i.isLt) = p.1.owner.val ∧
    (s.flatBuyerTargetWords G hG)[i.val]'(by
      simpa [flatBuyerTargetWords] using i.isLt) = p.1.target.val ∧
    (s.flatGoodKindWords G hG)[i.val]'(by
      simpa [flatGoodKindWords] using i.isLt) = p.2.kind ∧
    (s.flatGoodOwnerWords G hG)[i.val]'(by
      simpa [flatGoodOwnerWords] using i.isLt) =
        goodOwnerWord p.2.owner := by
  simp [flatBuyerKindWords, flatBuyerOwnerWords,
    flatBuyerTargetWords, flatGoodKindWords, flatGoodOwnerWords]

end ThresholdMarketScale
end FairDivision.FE.Hardness
