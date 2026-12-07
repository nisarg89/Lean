import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetIndex

/-!
# Arithmetic formulas for the market prefix-block indices

These equations expose the exact natural-number offsets computed by the
constructive equivalences. They are the bridge from a finite role table to
constant-many additions, a prefix scan, and the wire-neighbor rank scan in
the eventual machine-time proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A wire buyer has the product ordinal `neighbor-rank + degree * copy`
inside its local wire block. -/
theorem wireBuyerOffsetEquiv_val (v : Fin n)
    (t : Fin s.wireMultiplicity) (w : G.outNeighbors v) :
    ((s.wireBuyerOffsetEquiv G v) (t, w) : ℕ) =
      ((s.outNeighborOffsetEquiv G v) w : ℕ) +
        (G.outNeighbors v).card * (t : ℕ) := by
  rfl

/-- The global buyer index is the sum of all preceding vertex block sizes
plus the local six-way buyer offset. -/
theorem buyerOffsetEquiv_val (v : Fin n)
    (b : s.LocalBuyer G v) :
    ((s.buyerOffsetEquiv G) ⟨v, b⟩ : ℕ) =
      (∑ i : Fin v,
        s.listedBuyersAt
          (G.inNeighbors (Fin.castLE v.isLt.le i)).card
          (G.outNeighbors (Fin.castLE v.isLt.le i)).card) +
      ((s.localBuyerOffsetEquiv G v) b : ℕ) := by
  change (finSigmaFinEquiv
    (n := fun w : Fin n =>
      s.listedBuyersAt (G.inNeighbors w).card
        (G.outNeighbors w).card)
    ⟨v, (s.localBuyerOffsetEquiv G v) b⟩ : ℕ) = _
  exact finSigmaFinEquiv_apply _

/-- The listed-good index is the sum of preceding vertex good-block sizes
plus the local five-way good offset. -/
theorem listedGoodOffsetEquiv_val (v : Fin n)
    (g : s.LocalListedGood G v) :
    ((s.listedGoodOffsetEquiv G) ⟨v, g⟩ : ℕ) =
      (∑ i : Fin v,
        s.listedGoodsAt
          (G.outNeighbors (Fin.castLE v.isLt.le i)).card) +
      ((s.localGoodOffsetEquiv G v) g : ℕ) := by
  change (finSigmaFinEquiv
    (n := fun w : Fin n =>
      s.listedGoodsAt (G.outNeighbors w).card)
    ⟨v, (s.localGoodOffsetEquiv G v) g⟩ : ℕ) = _
  exact finSigmaFinEquiv_apply _

/-- The balancing-good block follows every listed good. -/
theorem goodOffsetEquiv_balancing_val
    (hG : G.IsAdmissible)
    (j : Fin (s.balancingGoodsCount G)) :
    ((s.goodOffsetEquiv G hG) (.inr j) : ℕ) =
      s.totalListedGoods G + (j : ℕ) := by
  simp [goodOffsetEquiv, finSumFinEquiv_apply_right]

end ThresholdMarketScale
end FairDivision.FE.Hardness
