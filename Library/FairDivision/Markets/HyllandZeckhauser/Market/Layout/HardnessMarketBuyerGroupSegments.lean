import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorSegment
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGroupCountExpr
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockDescriptorWords
import Mathlib.Tactic

/-!
# Exact six buyer-role segments

The buyer descriptor kind array follows the manuscript's six-group
order.  These addresses are relative to one source-vertex block and
are used by the counted kind writer.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

inductive BuyerGroup where
  | lower | upper | floor | wire | floorAnchor | upperAnchor
  deriving DecidableEq

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def buyerGroupSize (g : BuyerGroup) : ℕ :=
  let h := (G.inNeighbors v).card
  let o := (G.outNeighbors v).card
  match g with
  | .lower => s.lowerLinks h
  | .upper => s.upperBuyers o
  | .floor => s.floorBuyers o
  | .wire => s.wireMultiplicity * o
  | .floorAnchor => s.floorAnchors o
  | .upperAnchor => s.upperAnchors o

def buyerGroupStart (g : BuyerGroup) : ℕ :=
  let h := (G.inNeighbors v).card
  let o := (G.outNeighbors v).card
  match g with
  | .lower => 0
  | .upper => s.lowerLinks h
  | .floor => s.lowerLinks h + s.upperBuyers o
  | .wire => s.lowerLinks h + s.upperBuyers o +
      s.floorBuyers o
  | .floorAnchor => s.lowerLinks h + s.upperBuyers o +
      s.floorBuyers o + s.wireMultiplicity * o
  | .upperAnchor => s.lowerLinks h + s.upperBuyers o +
      s.floorBuyers o + s.wireMultiplicity * o +
      s.floorAnchors o

def buyerGroupCode : BuyerGroup → ℕ
  | .lower => 0
  | .upper => 1
  | .floor => 2
  | .wire => 3
  | .floorAnchor => 4
  | .upperAnchor => 5

def BuyerGroup.countGroup : BuyerGroup →
    MarketGroupCountExpr.Group
  | .lower => .lower
  | .upper => .upper
  | .floor => .floor
  | .wire => .wire
  | .floorAnchor => .floorAnchor
  | .upperAnchor => .upperAnchor

theorem buyerGroupSize_eq_count
    (g : BuyerGroup) (h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card) :
    s.buyerGroupSize G v g =
      (g.countGroup).count s h o := by
  subst h
  subst o
  cases g <;> rfl

theorem buyerGroupEnd_le (g : BuyerGroup) :
    s.buyerGroupStart G v g +
      s.buyerGroupSize G v g ≤
        s.listedBuyersAt (G.inNeighbors v).card
          (G.outNeighbors v).card := by
  cases g <;>
    simp only [buyerGroupStart, buyerGroupSize,
      listedBuyersAt] <;> omega

/-- Every index inside one buyer group has the group's role code. -/
theorem buyerBlockKind_at_group
    (g : BuyerGroup) (i : ℕ)
    (hstart : s.buyerGroupStart G v g ≤ i)
    (hfinish : i < s.buyerGroupStart G v g +
      s.buyerGroupSize G v g) :
    ((s.buyerBlockDescriptors G v).map
      (·.kind))[i]'(by
        rw [List.length_map,
          s.buyerBlockDescriptors_length G v]
        exact hfinish.trans_le
          (s.buyerGroupEnd_le G v g)) =
      buyerGroupCode g := by
  have hi : i < ((s.buyerBlockDescriptors G v).map (·.kind)).length := by
    rw [List.length_map, s.buyerBlockDescriptors_length G v]
    exact hfinish.trans_le (s.buyerGroupEnd_le G v g)
  rw [← List.getD_eq_getElem _ 0 hi, s.buyerBlockKinds G v]
  cases g with
  | lower =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          ([] : List ℕ)
          (List.replicate
            (s.upperBuyers (G.outNeighbors v).card) 1 ++
            List.replicate
              (s.floorBuyers (G.outNeighbors v).card) 2 ++
            List.replicate
              (s.wireMultiplicity *
                (G.outNeighbors v).card) 3 ++
            List.replicate
              (s.floorAnchors (G.outNeighbors v).card) 4 ++
            List.replicate
              (s.upperAnchors (G.outNeighbors v).card) 5)
          (s.lowerLinks (G.inNeighbors v).card) i 0
          (by simpa only [buyerGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [buyerGroupStart, buyerGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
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
            (s.lowerLinks (G.inNeighbors v).card) 0)
          (List.replicate
            (s.floorBuyers (G.outNeighbors v).card) 2 ++
            List.replicate
              (s.wireMultiplicity *
                (G.outNeighbors v).card) 3 ++
            List.replicate
              (s.floorAnchors (G.outNeighbors v).card) 4 ++
            List.replicate
              (s.upperAnchors (G.outNeighbors v).card) 5)
          (s.upperBuyers (G.outNeighbors v).card) i 1
          (by simpa only [buyerGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [buyerGroupStart, buyerGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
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
            (s.lowerLinks (G.inNeighbors v).card) 0 ++
            List.replicate
              (s.upperBuyers (G.outNeighbors v).card) 1)
          (List.replicate
            (s.wireMultiplicity *
              (G.outNeighbors v).card) 3 ++
            List.replicate
              (s.floorAnchors (G.outNeighbors v).card) 4 ++
            List.replicate
              (s.upperAnchors (G.outNeighbors v).card) 5)
          (s.floorBuyers (G.outNeighbors v).card) i 2
          (by simpa only [buyerGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [buyerGroupStart, buyerGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | wire =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowerLinks (G.inNeighbors v).card) 0 ++
            List.replicate
              (s.upperBuyers (G.outNeighbors v).card) 1 ++
            List.replicate
              (s.floorBuyers (G.outNeighbors v).card) 2)
          (List.replicate
            (s.floorAnchors (G.outNeighbors v).card) 4 ++
            List.replicate
              (s.upperAnchors (G.outNeighbors v).card) 5)
          (s.wireMultiplicity * (G.outNeighbors v).card)
          i 3
          (by simpa only [buyerGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [buyerGroupStart, buyerGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | floorAnchor =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowerLinks (G.inNeighbors v).card) 0 ++
            List.replicate
              (s.upperBuyers (G.outNeighbors v).card) 1 ++
            List.replicate
              (s.floorBuyers (G.outNeighbors v).card) 2 ++
            List.replicate
              (s.wireMultiplicity *
                (G.outNeighbors v).card) 3)
          (List.replicate
            (s.upperAnchors (G.outNeighbors v).card) 5)
          (s.floorAnchors (G.outNeighbors v).card)
          i 4
          (by simpa only [buyerGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [buyerGroupStart, buyerGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | upperAnchor =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowerLinks (G.inNeighbors v).card) 0 ++
            List.replicate
              (s.upperBuyers (G.outNeighbors v).card) 1 ++
            List.replicate
              (s.floorBuyers (G.outNeighbors v).card) 2 ++
            List.replicate
              (s.wireMultiplicity *
                (G.outNeighbors v).card) 3 ++
            List.replicate
              (s.floorAnchors (G.outNeighbors v).card) 4)
          ([] : List ℕ)
          (s.upperAnchors (G.outNeighbors v).card)
          i 5
          (by simpa only [buyerGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [buyerGroupStart, buyerGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
