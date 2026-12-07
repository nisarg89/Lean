import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorSegment
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGroupCountExpr
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockDescriptorWords
import Mathlib.Tactic

/-!
# Exact five good-role segments

The listed-good descriptor kind array is a concatenation of five
constant blocks.  Their starts and ends are the arithmetic addresses
used by the counted FE market writer.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

inductive GoodGroup where
  | low | middle | high | floorReference | upperReference
  deriving DecidableEq

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

/-- The exclusive population in each good role. -/
def goodGroupSize (g : GoodGroup) : ℕ :=
  let o := (G.outNeighbors v).card
  match g with
  | .low => s.lowGoods o
  | .middle => s.middleGoods o
  | .high => s.highGoods
  | .floorReference => s.floorReferenceGoods o
  | .upperReference => s.upperReferenceGoods o

/-- Local start address within this source vertex's good block. -/
def goodGroupStart (g : GoodGroup) : ℕ :=
  let o := (G.outNeighbors v).card
  match g with
  | .low => 0
  | .middle => s.lowGoods o
  | .high => s.lowGoods o + s.middleGoods o
  | .floorReference =>
      s.lowGoods o + s.middleGoods o + s.highGoods
  | .upperReference =>
      s.lowGoods o + s.middleGoods o + s.highGoods +
        s.floorReferenceGoods o

/-- The numeric role code stored at every position of a group. -/
def goodGroupCode : GoodGroup → ℕ
  | .low => 0
  | .middle => 1
  | .high => 2
  | .floorReference => 3
  | .upperReference => 4

/-- Convert the five-group selector to the shared group-size expression. -/
def GoodGroup.countGroup : GoodGroup →
    MarketGroupCountExpr.Group
  | .low => .low
  | .middle => .middle
  | .high => .high
  | .floorReference => .floorReference
  | .upperReference => .upperReference

theorem goodGroupSize_eq_count
    (g : GoodGroup) (h : ℕ) :
    s.goodGroupSize G v g =
      (g.countGroup).count s h
        (G.outNeighbors v).card := by
  cases g <;> rfl

theorem goodGroupEnd_le (g : GoodGroup) :
    s.goodGroupStart G v g +
      s.goodGroupSize G v g ≤
        s.listedGoodsAt (G.outNeighbors v).card := by
  cases g <;>
    simp only [goodGroupStart, goodGroupSize,
      listedGoodsAt] <;> omega

/-- Every index inside one group has that group's role code. -/
theorem goodBlockKind_at_group
    (g : GoodGroup) (i : ℕ)
    (hstart : s.goodGroupStart G v g ≤ i)
    (hfinish : i < s.goodGroupStart G v g +
      s.goodGroupSize G v g) :
    ((s.goodBlockDescriptors G v).map
      (·.kind))[i]'(by
        rw [List.length_map, s.goodBlockDescriptors_length G v]
        exact hfinish.trans_le (s.goodGroupEnd_le G v g)) =
      goodGroupCode g := by
  have hi : i < ((s.goodBlockDescriptors G v).map (·.kind)).length := by
    rw [List.length_map, s.goodBlockDescriptors_length G v]
    exact hfinish.trans_le (s.goodGroupEnd_le G v g)
  rw [← List.getD_eq_getElem _ 0 hi, s.goodBlockKinds G v]
  cases g with
  | low =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          ([] : List ℕ)
          (List.replicate
            (s.middleGoods (G.outNeighbors v).card) 1 ++
            List.replicate s.highGoods 2 ++
            List.replicate
              (s.floorReferenceGoods
                (G.outNeighbors v).card) 3 ++
            List.replicate
              (s.upperReferenceGoods
                (G.outNeighbors v).card) 4)
          (s.lowGoods (G.outNeighbors v).card) i 0
          (by simpa only [goodGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [goodGroupStart, goodGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | middle =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowGoods (G.outNeighbors v).card) 0)
          (List.replicate s.highGoods 2 ++
            List.replicate
              (s.floorReferenceGoods
                (G.outNeighbors v).card) 3 ++
            List.replicate
              (s.upperReferenceGoods
                (G.outNeighbors v).card) 4)
          (s.middleGoods (G.outNeighbors v).card) i 1
          (by simpa only [goodGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [goodGroupStart, goodGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | high =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowGoods (G.outNeighbors v).card) 0 ++
            List.replicate
              (s.middleGoods (G.outNeighbors v).card) 1)
          (List.replicate
            (s.floorReferenceGoods
              (G.outNeighbors v).card) 3 ++
            List.replicate
              (s.upperReferenceGoods
                (G.outNeighbors v).card) 4)
          s.highGoods i 2
          (by simpa only [goodGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [goodGroupStart, goodGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | floorReference =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowGoods (G.outNeighbors v).card) 0 ++
            List.replicate
              (s.middleGoods (G.outNeighbors v).card) 1 ++
            List.replicate s.highGoods 2)
          (List.replicate
            (s.upperReferenceGoods
              (G.outNeighbors v).card) 4)
          (s.floorReferenceGoods
            (G.outNeighbors v).card) i 3
          (by simpa only [goodGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [goodGroupStart, goodGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl
  | upperReference =>
      refine (congrArg (fun words : List ℕ => words.getD i 0) ?_).trans
        (MarketDescriptorSegment.getD_append_replicate_append
          (List.replicate
            (s.lowGoods (G.outNeighbors v).card) 0 ++
            List.replicate
              (s.middleGoods (G.outNeighbors v).card) 1 ++
            List.replicate s.highGoods 2 ++
            List.replicate
              (s.floorReferenceGoods
                (G.outNeighbors v).card) 3)
          ([] : List ℕ)
          (s.upperReferenceGoods
            (G.outNeighbors v).card) i 4
          (by simpa only [goodGroupStart, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hstart)
          (by simpa only [goodGroupStart, goodGroupSize, List.length_nil, List.length_append,
            List.length_replicate, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
            using hfinish))
      repeat first
        | rw [List.append_assoc]
        | rw [List.nil_append]
        | rw [List.append_nil]
      try rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
