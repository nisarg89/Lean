import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Prefix-block indices for the threshold market

Unlike a generic finite-type enumeration, these equivalences follow the
market construction: each vertex owns six consecutive buyer blocks and five
consecutive listed-good blocks, followed by balancing goods. The finite
out-neighbor subtype is ordered by the source vertex number. Mathlib's
`finSigmaFinEquiv` then places vertex blocks at prefix sums. This is the
structural index for a costed serializer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Increasing ordinal of an outgoing neighbor in the source graph. -/
def outNeighborOffsetEquiv (s : ThresholdMarketScale) (v : Fin n) :
    G.outNeighbors v ≃ Fin (G.outNeighbors v).card :=
  (Finset.orderIsoOfFin (G.outNeighbors v) rfl).toEquiv.symm

/-- Wire-buyer ordinals use a product block: multiplicity first, outgoing
neighbor rank second. -/
def wireBuyerOffsetEquiv (v : Fin n) :
    (Fin s.wireMultiplicity × G.outNeighbors v) ≃
      Fin (s.wireMultiplicity * (G.outNeighbors v).card) :=
  (Equiv.prodCongr (Equiv.refl _)
    (s.outNeighborOffsetEquiv G v)).trans finProdFinEquiv

private def buyerTail6 (v : Fin n) :
    (Fin (s.floorAnchors (G.outNeighbors v).card) ⊕
      Fin (s.upperAnchors (G.outNeighbors v).card)) ≃
      Fin (s.floorAnchors (G.outNeighbors v).card +
        s.upperAnchors (G.outNeighbors v).card) :=
  finSumFinEquiv

private def buyerTail5 (v : Fin n) :
    ((Fin s.wireMultiplicity × G.outNeighbors v) ⊕
      (Fin (s.floorAnchors (G.outNeighbors v).card) ⊕
        Fin (s.upperAnchors (G.outNeighbors v).card))) ≃
      Fin (s.wireMultiplicity * (G.outNeighbors v).card +
        (s.floorAnchors (G.outNeighbors v).card +
          s.upperAnchors (G.outNeighbors v).card)) :=
  (Equiv.sumCongr (s.wireBuyerOffsetEquiv G v)
    (s.buyerTail6 G v)).trans finSumFinEquiv

private def buyerTail4 (v : Fin n) :
    (Fin (s.floorBuyers (G.outNeighbors v).card) ⊕
      ((Fin s.wireMultiplicity × G.outNeighbors v) ⊕
        (Fin (s.floorAnchors (G.outNeighbors v).card) ⊕
          Fin (s.upperAnchors (G.outNeighbors v).card)))) ≃
      Fin (s.floorBuyers (G.outNeighbors v).card +
        (s.wireMultiplicity * (G.outNeighbors v).card +
          (s.floorAnchors (G.outNeighbors v).card +
            s.upperAnchors (G.outNeighbors v).card))) :=
  (Equiv.sumCongr (Equiv.refl _) (s.buyerTail5 G v)).trans
    finSumFinEquiv

private def buyerTail3 (v : Fin n) :
    (Fin (s.upperBuyers (G.outNeighbors v).card) ⊕
      (Fin (s.floorBuyers (G.outNeighbors v).card) ⊕
        ((Fin s.wireMultiplicity × G.outNeighbors v) ⊕
          (Fin (s.floorAnchors (G.outNeighbors v).card) ⊕
            Fin (s.upperAnchors (G.outNeighbors v).card))))) ≃
      Fin (s.upperBuyers (G.outNeighbors v).card +
        (s.floorBuyers (G.outNeighbors v).card +
          (s.wireMultiplicity * (G.outNeighbors v).card +
            (s.floorAnchors (G.outNeighbors v).card +
              s.upperAnchors (G.outNeighbors v).card)))) :=
  (Equiv.sumCongr (Equiv.refl _) (s.buyerTail4 G v)).trans
    finSumFinEquiv

/-- Explicit local six-block buyer index. -/
def localBuyerOffsetEquiv (v : Fin n) :
    s.LocalBuyer G v ≃
      Fin (s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card) :=
  ((Equiv.sumCongr (Equiv.refl _)
      (s.buyerTail3 G v)).trans finSumFinEquiv).trans
    (finCongr (by simp [listedBuyersAt, Nat.add_assoc]))

private def goodTail5 (v : Fin n) :
    (Fin (s.floorReferenceGoods (G.outNeighbors v).card) ⊕
      Fin (s.upperReferenceGoods (G.outNeighbors v).card)) ≃
      Fin (s.floorReferenceGoods (G.outNeighbors v).card +
        s.upperReferenceGoods (G.outNeighbors v).card) :=
  finSumFinEquiv

private def goodTail4 (v : Fin n) :
    (Fin s.highGoods ⊕
      (Fin (s.floorReferenceGoods (G.outNeighbors v).card) ⊕
        Fin (s.upperReferenceGoods (G.outNeighbors v).card))) ≃
      Fin (s.highGoods +
        (s.floorReferenceGoods (G.outNeighbors v).card +
          s.upperReferenceGoods (G.outNeighbors v).card)) :=
  (Equiv.sumCongr (Equiv.refl _) (s.goodTail5 G v)).trans
    finSumFinEquiv

private def goodTail3 (v : Fin n) :
    (Fin (s.middleGoods (G.outNeighbors v).card) ⊕
      (Fin s.highGoods ⊕
        (Fin (s.floorReferenceGoods (G.outNeighbors v).card) ⊕
          Fin (s.upperReferenceGoods (G.outNeighbors v).card)))) ≃
      Fin (s.middleGoods (G.outNeighbors v).card +
        (s.highGoods +
          (s.floorReferenceGoods (G.outNeighbors v).card +
            s.upperReferenceGoods (G.outNeighbors v).card))) :=
  (Equiv.sumCongr (Equiv.refl _) (s.goodTail4 G v)).trans
    finSumFinEquiv

/-- Explicit local five-block listed-good index. -/
def localGoodOffsetEquiv (v : Fin n) :
    s.LocalListedGood G v ≃
      Fin (s.listedGoodsAt (G.outNeighbors v).card) :=
  ((Equiv.sumCongr (Equiv.refl _)
      (s.goodTail3 G v)).trans finSumFinEquiv).trans
    (finCongr (by simp [listedGoodsAt, Nat.add_assoc]))

/-- Explicit global buyer index: source-vertex prefix followed by local
buyer-group offset. -/
def buyerOffsetEquiv :
    s.ListedBuyer G ≃ Fin (s.marketSize G) :=
  (Equiv.sigmaCongrRight
    (fun v => s.localBuyerOffsetEquiv G v)).trans
    ((finSigmaFinEquiv
      (n := fun v : Fin n =>
        s.listedBuyersAt (G.inNeighbors v).card
          (G.outNeighbors v).card)).trans
      (finCongr (by rfl)))

/-- Explicit listed-good prefix index. -/
def listedGoodOffsetEquiv :
    s.ListedGood G ≃ Fin (s.totalListedGoods G) :=
  (Equiv.sigmaCongrRight
    (fun v => s.localGoodOffsetEquiv G v)).trans
    ((finSigmaFinEquiv
      (n := fun v : Fin n =>
        s.listedGoodsAt (G.outNeighbors v).card)).trans
      (finCongr (by rfl)))

/-- Full good index: listed-good prefix blocks, then zero-valued balancing
goods. -/
def goodOffsetEquiv (hG : G.IsAdmissible) :
    s.MarketGood G ≃ Fin (s.marketSize G) :=
  (Equiv.sumCongr (s.listedGoodOffsetEquiv G)
    (Equiv.refl _)).trans
    (finSumFinEquiv.trans
      (finCongr (s.listedGoods_add_balancing_eq_buyers G hG)))

end ThresholdMarketScale
end FairDivision.FE.Hardness
