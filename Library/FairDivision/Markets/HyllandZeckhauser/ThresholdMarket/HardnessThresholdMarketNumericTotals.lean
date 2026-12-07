import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphInDegreeLoopRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# FE market population from numeric degree arrays

The graph-to-market machine has numeric incoming and outgoing degree
arrays.  Its buyer and listed-good totals are sums of the manuscript's
six and five local block sizes evaluated at those words.  These source
identities identify the numeric totals with the semantic finite-type
market size.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)

/-- Buyer population computed from represented degree arrays. -/
def numericTotalBuyers (indegree outdegree : List ℕ) : ℕ :=
  ∑ v : Fin n,
    s.listedBuyersAt
      (indegree.getD v.val 0) (outdegree.getD v.val 0)

/-- Listed-good population computed from represented outdegrees. -/
def numericTotalListedGoods (outdegree : List ℕ) : ℕ :=
  ∑ v : Fin n,
    s.listedGoodsAt (outdegree.getD v.val 0)

/-- The total number of zero-valued balancing goods. -/
def numericBalancingGoods
    (indegree outdegree : List ℕ) : ℕ :=
  s.numericTotalBuyers (n := n) indegree outdegree -
    s.numericTotalListedGoods (n := n) outdegree

theorem graphInDegreeWords_getD
    (G : ThresholdGraph n) (v : Fin n) :
    (graphInDegreeWords G).getD v.val 0 =
      (G.inNeighbors v).card := by
  have hv : v.val < (graphInDegreeWords G).length := by
    simpa [graphInDegreeWords_length] using v.isLt
  rw [List.getD_eq_getElem _ _ hv]
  exact graphInDegreeWords_at G v

theorem graphOutDegreeWords_getD
    (G : ThresholdGraph n) (v : Fin n) :
    (graphOutDegreeWords G).getD v.val 0 =
      (G.outNeighbors v).card := by
  have hv : v.val < (graphOutDegreeWords G).length := by
    simpa [graphOutDegreeWords_length] using v.isLt
  rw [List.getD_eq_getElem _ _ hv]
  exact graphOutDegreeWords_at G v

theorem numericTotalBuyers_graph
    (G : ThresholdGraph n) :
    s.numericTotalBuyers (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G) =
      s.totalListedBuyers G := by
  unfold numericTotalBuyers totalListedBuyers
  apply Finset.sum_congr rfl
  intro v _
  rw [graphInDegreeWords_getD G v,
    graphOutDegreeWords_getD G v]

theorem numericTotalListedGoods_graph
    (G : ThresholdGraph n) :
    s.numericTotalListedGoods (n := n) (graphOutDegreeWords G) =
      s.totalListedGoods G := by
  unfold numericTotalListedGoods totalListedGoods
  apply Finset.sum_congr rfl
  intro v _
  rw [graphOutDegreeWords_getD G v]

theorem numericBalancingGoods_graph
    (G : ThresholdGraph n) :
    s.numericBalancingGoods (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G) =
      s.balancingGoodsCount G := by
  rw [numericBalancingGoods,
    s.numericTotalBuyers_graph G,
    s.numericTotalListedGoods_graph G]
  rfl

/-- The machine-computed buyer total is the square market dimension. -/
theorem numericTotalBuyers_eq_marketSize
    (G : ThresholdGraph n) :
    s.numericTotalBuyers (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G) =
      s.marketSize G := by
  simpa [marketSize] using
    s.numericTotalBuyers_graph G

end ThresholdMarketScale
end FairDivision.FE.Hardness
