import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorOrdinalList

/-!
# Exact local descriptor block order

The six row groups and five listed-column groups are emitted in the
order of the local finite-sum offset equivalences.  In particular the
wire group uses the outgoing-neighbor ordinal inside the product, so its
`target` field agrees with the fourth block's descriptor list.
Source staged under the no-build instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

private def buyerLocalOrderedEquiv (v : Fin n) :
    s.LocalBuyer G v ≃
      Fin (s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card) :=
  (MarketDescriptorOrdinalList.orderedSum6
    (Equiv.refl (Fin (s.lowerLinks (G.inNeighbors v).card)))
    (Equiv.refl (Fin (s.upperBuyers (G.outNeighbors v).card)))
    (Equiv.refl (Fin (s.floorBuyers (G.outNeighbors v).card)))
    (s.wireBuyerOffsetEquiv G v)
    (Equiv.refl (Fin (s.floorAnchors (G.outNeighbors v).card)))
    (Equiv.refl (Fin (s.upperAnchors (G.outNeighbors v).card)))).trans
    (finCongr (by simp [listedBuyersAt, Nat.add_assoc]))

private def goodLocalOrderedEquiv (v : Fin n) :
    s.LocalListedGood G v ≃
      Fin (s.listedGoodsAt (G.outNeighbors v).card) :=
  (MarketDescriptorOrdinalList.orderedSum5
    (Equiv.refl (Fin (s.lowGoods (G.outNeighbors v).card)))
    (Equiv.refl (Fin (s.middleGoods (G.outNeighbors v).card)))
    (Equiv.refl (Fin s.highGoods))
    (Equiv.refl (Fin (s.floorReferenceGoods
      (G.outNeighbors v).card)))
    (Equiv.refl (Fin (s.upperReferenceGoods
      (G.outNeighbors v).card)))).trans
    (finCongr (by simp [listedGoodsAt, Nat.add_assoc]))

/-- The named six-way ordered equivalence is definitionally the original
local buyer offset; no alternative index convention is introduced. -/
private theorem buyerLocalOrderedEquiv_eq (v : Fin n) :
    s.buyerLocalOrderedEquiv G v = s.localBuyerOffsetEquiv G v := by
  apply Equiv.ext
  intro b
  rcases b with b | b | b | b | b | b <;> rfl

/-- Likewise for the five-way listed-good offset. -/
private theorem goodLocalOrderedEquiv_eq (v : Fin n) :
    s.goodLocalOrderedEquiv G v = s.localGoodOffsetEquiv G v := by
  apply Equiv.ext
  intro g
  rcases g with g | g | g | g | g <;> rfl

/-- At one source vertex, enumerating buyer ordinals gives exactly the
six descriptor blocks in the order printed by the market writer. -/
theorem buyerBlockDescriptors_eq_localOfFn (v : Fin n) :
    s.buyerBlockDescriptors G v =
      List.ofFn (fun i : Fin
          (s.listedBuyersAt (G.inNeighbors v).card
            (G.outNeighbors v).card) =>
        buyerTagDescriptor (s.buyerRole G
          ⟨v, (s.localBuyerOffsetEquiv G v).symm i⟩)) := by
  rw [← s.buyerLocalOrderedEquiv_eq G v]
  unfold buyerLocalOrderedEquiv
  rw [MarketDescriptorOrdinalList.ofFn_finCongr _ _
    (fun b : s.LocalBuyer G v =>
      buyerTagDescriptor (s.buyerRole G ⟨v, b⟩))]
  rw [MarketDescriptorOrdinalList.ofFn_orderedSum6 _ _ _ _ _ _
    (fun b : s.LocalBuyer G v =>
      buyerTagDescriptor (s.buyerRole G ⟨v, b⟩))]
  simp only [Equiv.refl_symm, Equiv.refl_apply,
    buyerRole, buyerTagDescriptor,
    MarketDescriptorOrdinalList.ofFn_const_block]
  rfl

/-- At one source vertex, enumerating listed-good ordinals gives exactly
the five descriptor blocks in the order printed by the market writer. -/
theorem goodBlockDescriptors_eq_localOfFn (v : Fin n) :
    s.goodBlockDescriptors G v =
      List.ofFn (fun i : Fin
          (s.listedGoodsAt (G.outNeighbors v).card) =>
        goodTagDescriptor (s.goodRole G
          (.inl ⟨v, (s.localGoodOffsetEquiv G v).symm i⟩))) := by
  rw [← s.goodLocalOrderedEquiv_eq G v]
  unfold goodLocalOrderedEquiv
  rw [MarketDescriptorOrdinalList.ofFn_finCongr _ _
    (fun g : s.LocalListedGood G v =>
      goodTagDescriptor (s.goodRole G (.inl ⟨v, g⟩)))]
  rw [MarketDescriptorOrdinalList.ofFn_orderedSum5 _ _ _ _ _
    (fun g : s.LocalListedGood G v =>
      goodTagDescriptor (s.goodRole G (.inl ⟨v, g⟩)))]
  simp only [Equiv.refl_symm, Equiv.refl_apply,
    goodRole, goodTagDescriptor,
    MarketDescriptorOrdinalList.ofFn_const_block]
  rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
