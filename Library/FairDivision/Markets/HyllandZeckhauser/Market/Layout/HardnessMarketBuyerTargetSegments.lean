import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerGroupSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketWireTargetOrder
import Mathlib.Tactic

/-!
# Constant and wire portions of local buyer targets

Five buyer groups target their own source vertex.  Only the wire group
uses a different vertex, in the repeated sorted-neighbor order proved
separately.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def buyerBlockTargetWords : List ℕ :=
  (s.buyerBlockDescriptors G v).map (fun d => d.target.val)

theorem buyerBlockTargetWords_length :
    (s.buyerBlockTargetWords G v).length =
      s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card := by
  simpa [buyerBlockTargetWords] using
    s.buyerBlockDescriptors_length G v

theorem buyerBlockTarget_at_nonwire
    (g : BuyerGroup) (hg : g ≠ .wire)
    (i : ℕ)
    (hstart : s.buyerGroupStart G v g ≤ i)
    (hfinish : i < s.buyerGroupStart G v g +
      s.buyerGroupSize G v g) :
    (s.buyerBlockTargetWords G v)[i]'(by
      rw [s.buyerBlockTargetWords_length G v]
      exact hfinish.trans_le
        (s.buyerGroupEnd_le G v g)) = v.val := by
  have hi : i < (s.buyerBlockTargetWords G v).length := by
    rw [s.buyerBlockTargetWords_length G v]
    exact hfinish.trans_le (s.buyerGroupEnd_le G v g)
  rw [← List.getD_eq_getElem _ 0 hi]
  change ((s.buyerBlockDescriptors G v).map (fun d => d.target.val)).getD i 0 = v.val
  rw [s.buyerBlockTargets G v]
  cases g with
  | lower =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          ([] : List ℕ)
          (List.replicate
            (s.upperBuyers (G.outNeighbors v).card) v.val ++
            List.replicate
              (s.floorBuyers (G.outNeighbors v).card) v.val ++
            s.wireTargetWords G v ++
            List.replicate
              (s.floorAnchors (G.outNeighbors v).card) v.val ++
            List.replicate
              (s.upperAnchors (G.outNeighbors v).card) v.val)
          (s.lowerLinks (G.inNeighbors v).card)
          i v.val
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart] using hstart)
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart, buyerGroupSize]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | upper =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowerLinks (G.inNeighbors v).card) v.val)
          (List.replicate
            (s.floorBuyers (G.outNeighbors v).card) v.val ++
            s.wireTargetWords G v ++
            List.replicate
              (s.floorAnchors (G.outNeighbors v).card) v.val ++
            List.replicate
              (s.upperAnchors (G.outNeighbors v).card) v.val)
          (s.upperBuyers (G.outNeighbors v).card)
          i v.val
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart] using hstart)
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart, buyerGroupSize]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | floor =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowerLinks (G.inNeighbors v).card) v.val ++
            List.replicate
              (s.upperBuyers (G.outNeighbors v).card) v.val)
          (s.wireTargetWords G v ++
            List.replicate
              (s.floorAnchors (G.outNeighbors v).card) v.val ++
            List.replicate
              (s.upperAnchors (G.outNeighbors v).card) v.val)
          (s.floorBuyers (G.outNeighbors v).card)
          i v.val
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart] using hstart)
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart, buyerGroupSize]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | wire => exact False.elim (hg rfl)
  | floorAnchor =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowerLinks (G.inNeighbors v).card) v.val ++
            List.replicate
              (s.upperBuyers (G.outNeighbors v).card) v.val ++
            List.replicate
              (s.floorBuyers (G.outNeighbors v).card) v.val ++
            s.wireTargetWords G v)
          (List.replicate
            (s.upperAnchors (G.outNeighbors v).card) v.val)
          (s.floorAnchors (G.outNeighbors v).card)
          i v.val
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart,
            s.wireTargetWords_length G v] using hstart)
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart, buyerGroupSize,
            s.wireTargetWords_length G v] using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | upperAnchor =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowerLinks (G.inNeighbors v).card) v.val ++
            List.replicate
              (s.upperBuyers (G.outNeighbors v).card) v.val ++
            List.replicate
              (s.floorBuyers (G.outNeighbors v).card) v.val ++
            s.wireTargetWords G v ++
            List.replicate
              (s.floorAnchors (G.outNeighbors v).card) v.val)
          ([] : List ℕ)
          (s.upperAnchors (G.outNeighbors v).card)
          i v.val
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart,
            s.wireTargetWords_length G v] using hstart)
          (by simpa only [List.length_nil, List.length_replicate, List.length_append,
            Nat.add_zero, Nat.zero_add, Nat.add_assoc, buyerGroupStart, buyerGroupSize,
            s.wireTargetWords_length G v] using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
