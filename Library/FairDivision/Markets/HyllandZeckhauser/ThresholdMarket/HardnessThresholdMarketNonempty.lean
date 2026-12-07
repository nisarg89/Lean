import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketCounts

/-!
# A strictly positive balancing-good reserve

The source market requires at least one good valued zero by every buyer.
The count proof gives a strict local surplus at every graph vertex, hence a
strict global surplus for an admissible nonempty graph. This isolates the
nonemptiness part of the paper's balancing-goods lemma from utility-table
construction and allocation rounding.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Each source vertex contributes at least one balancing good. -/
theorem listedGoodsAt_lt_listedBuyersAt
    (s : ThresholdMarketScale) (h o : ℕ)
    (hh : h ≤ 2) (ho : 1 ≤ o) :
    s.listedGoodsAt o < s.listedBuyersAt h o := by
  have hko : 28032 ≤ s.k * o := by
    apply s.k_lower.trans
    simpa using Nat.mul_le_mul_left s.k ho
  have hbase :
      s.lowGoods o + s.middleGoods o + s.highGoods <
      s.lowerLinks h + s.upperBuyers o + s.floorBuyers o +
        s.wireMultiplicity * o := by
    unfold lowGoods middleGoods highGoods lowerLinks upperBuyers
      floorBuyers wireMultiplicity
    simp only [mul_assoc]
    omega
  have hfloor : s.floorReferenceGoods o ≤ s.floorAnchors o := by
    have hratio := s.floorReferenceGoods_three_le_two_anchors o
    omega
  have hupper : s.upperReferenceGoods o ≤ s.upperAnchors o := by
    have hratio := s.upperReferenceGoods_three_le_two_anchors o
    omega
  unfold listedGoodsAt listedBuyersAt
  omega

/-- A nonempty admissible graph gives strictly fewer listed goods than
buyers. Thus the padding group of zero-utility goods is nonempty. -/
theorem totalListedGoods_lt_totalListedBuyers {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    s.totalListedGoods G < s.totalListedBuyers G := by
  rcases hG with ⟨hn, hin, hout⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  unfold totalListedGoods totalListedBuyers
  apply Finset.sum_lt_sum_of_nonempty hne
  intro v _
  exact s.listedGoodsAt_lt_listedBuyersAt
    (G.inNeighbors v).card (G.outNeighbors v).card
    (hin v) (hout v).1

/-- At least one universally worthless balancing good exists. -/
theorem balancingGoodsCount_pos {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    0 < s.balancingGoodsCount G := by
  have hlt := s.totalListedGoods_lt_totalListedBuyers G hG
  unfold balancingGoodsCount
  omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
