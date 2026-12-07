import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixLoopRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNumericTotals
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNumericPrefixes
import Mathlib.Algebra.BigOperators.Fin

/-!
# Numeric local buyer and good populations for FE market prefixes

Each source vertex contributes one buyer-block size and one
listed-good-block size.  These numeric lists are exactly the inputs of
the shared costed prefix scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketBlockPrefixWords

variable {n : ℕ} (s : ThresholdMarketScale)

/-- Local buyer populations, calculated from degree words. -/
def buyerLocalWords
    (indegree outdegree : List ℕ) : List ℕ :=
  List.ofFn (fun v : Fin n =>
    s.listedBuyersAt
      (indegree.getD v.val 0) (outdegree.getD v.val 0))

/-- Local listed-good populations, calculated from outdegrees. -/
def goodLocalWords (outdegree : List ℕ) : List ℕ :=
  List.ofFn (fun v : Fin n =>
    s.listedGoodsAt (outdegree.getD v.val 0))

theorem buyerLocalWords_length
    (indegree outdegree : List ℕ) :
    (s.buyerLocalWords (n := n) indegree outdegree).length = n := by
  simp [buyerLocalWords]

theorem goodLocalWords_length (outdegree : List ℕ) :
    (s.goodLocalWords (n := n) outdegree).length = n := by
  simp [goodLocalWords]

theorem buyerLocalWords_getD
    (indegree outdegree : List ℕ)
    (v : Fin n) :
    (s.buyerLocalWords (n := n) indegree outdegree).getD v.val 0 =
      s.listedBuyersAt
        (indegree.getD v.val 0) (outdegree.getD v.val 0) := by
  have hv : v.val <
      (s.buyerLocalWords (n := n) indegree outdegree).length := by
    simpa [s.buyerLocalWords_length] using v.isLt
  rw [List.getD_eq_getElem _ _ hv]
  simp [buyerLocalWords]

theorem goodLocalWords_getD
    (outdegree : List ℕ) (v : Fin n) :
    (s.goodLocalWords (n := n) outdegree).getD v.val 0 =
      s.listedGoodsAt (outdegree.getD v.val 0) := by
  have hv : v.val <
      (s.goodLocalWords (n := n) outdegree).length := by
    simpa [s.goodLocalWords_length] using v.isLt
  rw [List.getD_eq_getElem _ _ hv]
  simp [goodLocalWords]

theorem buyerLocalPrefix_eq_numericPrefix
    (indegree outdegree : List ℕ)
    (i : ℕ) (hi : i ≤ n) :
    prefixSum (s.buyerLocalWords (n := n) indegree outdegree) i =
      s.numericBuyerPrefix indegree outdegree i := by
  unfold prefixSum numericBuyerPrefix
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n :=
    (Finset.mem_range.mp hj).trans_le hi
  simpa using s.buyerLocalWords_getD
    indegree outdegree ⟨j, hjn⟩

theorem goodLocalPrefix_eq_numericPrefix
    (outdegree : List ℕ)
    (i : ℕ) (hi : i ≤ n) :
    prefixSum (s.goodLocalWords (n := n) outdegree) i =
      s.numericGoodPrefix outdegree i := by
  unfold prefixSum numericGoodPrefix
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n :=
    (Finset.mem_range.mp hj).trans_le hi
  simpa using s.goodLocalWords_getD
    outdegree ⟨j, hjn⟩

theorem buyerLocalWords_total
    (G : ThresholdGraph n) :
    prefixSum
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) n =
      s.marketSize G := by
  rw [s.buyerLocalPrefix_eq_numericPrefix _ _ n le_rfl]
  have hsum :
      s.numericBuyerPrefix
        (graphInDegreeWords G) (graphOutDegreeWords G) n =
      s.numericTotalBuyers (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G) := by
    unfold numericBuyerPrefix numericTotalBuyers
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      s.listedBuyersAt ((graphInDegreeWords G).getD j 0) ((graphOutDegreeWords G).getD j 0)) n).symm
  rw [hsum, s.numericTotalBuyers_eq_marketSize G]

theorem goodLocalWords_total
    (G : ThresholdGraph n) :
    prefixSum
      (s.goodLocalWords (n := n) (graphOutDegreeWords G)) n =
      s.totalListedGoods G := by
  rw [s.goodLocalPrefix_eq_numericPrefix _ n le_rfl]
  have hsum :
      s.numericGoodPrefix (graphOutDegreeWords G) n =
      s.numericTotalListedGoods (n := n) (graphOutDegreeWords G) := by
    unfold numericGoodPrefix numericTotalListedGoods
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      s.listedGoodsAt ((graphOutDegreeWords G).getD j 0)) n).symm
  rw [hsum, s.numericTotalListedGoods_graph G]

theorem buyerLocalWords_total_bounded
    (G : ThresholdGraph n) (B : ℕ)
    (hB : s.marketSize G < B) :
    prefixSum
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)).length < B := by
  rw [s.buyerLocalWords_length,
    s.buyerLocalWords_total G]
  exact hB

theorem goodLocalWords_total_bounded
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (hB : s.marketSize G < B) :
    prefixSum
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))
      (s.goodLocalWords (n := n) (graphOutDegreeWords G)).length < B := by
  rw [s.goodLocalWords_length,
    s.goodLocalWords_total G]
  have hle := s.totalListedGoods_le_totalListedBuyers G hG
  exact hle.trans_lt hB

end ThresholdMarketScale
end FairDivision.FE.Hardness
