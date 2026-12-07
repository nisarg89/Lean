import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericDescriptorWords
import Mathlib.Tactic

/-!
# Explicit block-order market descriptors

The costed FE reduction writes one descriptor group at a time.  These
lists give its intended row and column order directly: six buyer
blocks and five listed-good blocks per source vertex, followed by
zero-valued balancing goods.  The wire block uses the same neighbor
rank and multiplicity order as the finite market index equivalence.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

/-- All six numeric buyer descriptor groups owned by one graph vertex. -/
def buyerBlockDescriptors (v : Fin n) :
    List (BuyerTagDescriptor n) :=
  List.replicate (s.lowerLinks (G.inNeighbors v).card)
      ⟨0, v, v⟩ ++
  List.replicate (s.upperBuyers (G.outNeighbors v).card)
      ⟨1, v, v⟩ ++
  List.replicate (s.floorBuyers (G.outNeighbors v).card)
      ⟨2, v, v⟩ ++
  List.ofFn (fun t : Fin
      (s.wireMultiplicity * (G.outNeighbors v).card) =>
        (⟨3, v,
          ((s.wireBuyerOffsetEquiv G v).symm t).2.1⟩ :
          BuyerTagDescriptor n)) ++
  List.replicate (s.floorAnchors (G.outNeighbors v).card)
      ⟨4, v, v⟩ ++
  List.replicate (s.upperAnchors (G.outNeighbors v).card)
      ⟨5, v, v⟩

/-- All five numeric listed-good descriptor groups at one vertex. -/
def goodBlockDescriptors (v : Fin n) :
    List (GoodTagDescriptor n) :=
  List.replicate (s.lowGoods (G.outNeighbors v).card)
      ⟨0, some v⟩ ++
  List.replicate (s.middleGoods (G.outNeighbors v).card)
      ⟨1, some v⟩ ++
  List.replicate s.highGoods
      ⟨2, some v⟩ ++
  List.replicate (s.floorReferenceGoods
      (G.outNeighbors v).card)
      ⟨3, some v⟩ ++
  List.replicate (s.upperReferenceGoods
      (G.outNeighbors v).card)
      ⟨4, some v⟩

theorem buyerBlockDescriptors_length (v : Fin n) :
    (s.buyerBlockDescriptors G v).length =
      s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card := by
  simp [buyerBlockDescriptors, listedBuyersAt,
    Nat.add_assoc]

theorem goodBlockDescriptors_length (v : Fin n) :
    (s.goodBlockDescriptors G v).length =
      s.listedGoodsAt (G.outNeighbors v).card := by
  simp [goodBlockDescriptors, listedGoodsAt,
    Nat.add_assoc]

/-- The graph-order concatenation of all local buyer blocks. -/
def buyerDescriptorsByBlocks : List (BuyerTagDescriptor n) :=
  (List.finRange n).flatMap (s.buyerBlockDescriptors G)

/-- Listed goods precede the balancing tail. -/
def goodDescriptorsByBlocks : List (GoodTagDescriptor n) :=
  (List.finRange n).flatMap (s.goodBlockDescriptors G) ++
    List.replicate (s.balancingGoodsCount G) ⟨5, none⟩

theorem buyerBlockDescriptors_kind_le (v : Fin n) :
    ∀ b ∈ s.buyerBlockDescriptors G v, b.kind ≤ 5 := by
  intro b hb
  simp [buyerBlockDescriptors, List.mem_ofFn] at hb
  rcases hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp


theorem goodBlockDescriptors_kind_le (v : Fin n) :
    ∀ g ∈ s.goodBlockDescriptors G v, g.kind ≤ 5 := by
  intro g hg
  simp [goodBlockDescriptors] at hg
  rcases hg with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp


end ThresholdMarketScale
end FairDivision.FE.Hardness
