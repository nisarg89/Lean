import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericBlockDescriptors
import Mathlib.Tactic

/-!
# Scalar words within FE descriptor blocks

The role code and owner fields are constant on the manuscript's local
buyer and good groups.  Wire targets are the only variable field:
they follow the outgoing-neighbor rank inside each wire copy.
These are the target-list equations for the counted group writer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketNumericDecision

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

/-- Good-role codes by local group. -/
theorem goodBlockKinds :
    (s.goodBlockDescriptors G v).map (·.kind) =
      List.replicate (s.lowGoods (G.outNeighbors v).card) 0 ++
      List.replicate (s.middleGoods (G.outNeighbors v).card) 1 ++
      List.replicate s.highGoods 2 ++
      List.replicate (s.floorReferenceGoods
        (G.outNeighbors v).card) 3 ++
      List.replicate (s.upperReferenceGoods
        (G.outNeighbors v).card) 4 := by
  simp [goodBlockDescriptors, List.map_append]

/-- Every listed good in a local block has its graph vertex as owner. -/
theorem goodBlockOwners :
    (s.goodBlockDescriptors G v).map
      (fun d => goodOwnerWord d.owner) =
        List.replicate (s.listedGoodsAt
          (G.outNeighbors v).card) v.val := by
  simp only [goodBlockDescriptors, listedGoodsAt,
    List.map_append, List.map_replicate, goodOwnerWord,
    List.replicate_append_replicate]

/-- Buyer-role codes by local group, including the wire block. -/
theorem buyerBlockKinds :
    (s.buyerBlockDescriptors G v).map (·.kind) =
      List.replicate (s.lowerLinks (G.inNeighbors v).card) 0 ++
      List.replicate (s.upperBuyers (G.outNeighbors v).card) 1 ++
      List.replicate (s.floorBuyers (G.outNeighbors v).card) 2 ++
      List.replicate
        (s.wireMultiplicity * (G.outNeighbors v).card) 3 ++
      List.replicate (s.floorAnchors (G.outNeighbors v).card) 4 ++
      List.replicate (s.upperAnchors (G.outNeighbors v).card) 5 := by
  simp only [buyerBlockDescriptors, List.map_append,
    List.map_replicate, List.map_ofFn, Function.comp_def,
    List.ofFn_const]

/-- All buyers in a local block are charged to its source vertex. -/
theorem buyerBlockOwners :
    (s.buyerBlockDescriptors G v).map
      (fun d => d.owner.val) =
        List.replicate
          (s.listedBuyersAt (G.inNeighbors v).card
            (G.outNeighbors v).card) v.val := by
  simp only [buyerBlockDescriptors, listedBuyersAt,
    List.map_append, List.map_replicate, List.map_ofFn,
    Function.comp_def, List.ofFn_const,
    List.replicate_append_replicate]

/-- Outside the wire block, each buyer's target is its own source
vertex.  The wire slice uses the inverse product ordinal. -/
theorem buyerBlockTargets :
    (s.buyerBlockDescriptors G v).map
      (fun d => d.target.val) =
      List.replicate (s.lowerLinks (G.inNeighbors v).card) v.val ++
      List.replicate (s.upperBuyers (G.outNeighbors v).card) v.val ++
      List.replicate (s.floorBuyers (G.outNeighbors v).card) v.val ++
      List.ofFn (fun t : Fin
        (s.wireMultiplicity * (G.outNeighbors v).card) =>
          ((s.wireBuyerOffsetEquiv G v).symm t).2.1.val) ++
      List.replicate (s.floorAnchors (G.outNeighbors v).card) v.val ++
      List.replicate (s.upperAnchors (G.outNeighbors v).card) v.val := by
  simp only [buyerBlockDescriptors, List.map_append,
    List.map_replicate, List.map_ofFn, Function.comp_def]

end ThresholdMarketScale
end FairDivision.FE.Hardness
