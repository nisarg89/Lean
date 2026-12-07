import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNumericTotals
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetFormula
import Mathlib.Algebra.BigOperators.Fin

/-!
# Numeric prefix positions of FE market blocks

The market serializer locates a buyer or listed good by scanning local
block sizes from earlier source vertices.  The summands depend only on
the numeric degree arrays produced by graph preprocessing.  These
identities connect that prefix arithmetic with the manuscript's
explicit finite-type offsets.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)

/-- Number of buyer rows before source vertex `i`. -/
def numericBuyerPrefix
    (indegree outdegree : List ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i,
    s.listedBuyersAt
      (indegree.getD j 0) (outdegree.getD j 0)

/-- Number of listed-good columns before source vertex `i`. -/
def numericGoodPrefix
    (outdegree : List ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i,
    s.listedGoodsAt (outdegree.getD j 0)

theorem numericBuyerPrefix_zero
    (indegree outdegree : List ℕ) :
    s.numericBuyerPrefix indegree outdegree 0 = 0 := by
  simp [numericBuyerPrefix]

theorem numericGoodPrefix_zero (outdegree : List ℕ) :
    s.numericGoodPrefix outdegree 0 = 0 := by
  simp [numericGoodPrefix]

theorem numericBuyerPrefix_succ
    (indegree outdegree : List ℕ) (i : ℕ) :
    s.numericBuyerPrefix indegree outdegree (i + 1) =
      s.numericBuyerPrefix indegree outdegree i +
        s.listedBuyersAt
          (indegree.getD i 0) (outdegree.getD i 0) := by
  simp [numericBuyerPrefix, Finset.sum_range_succ]

theorem numericGoodPrefix_succ
    (outdegree : List ℕ) (i : ℕ) :
    s.numericGoodPrefix outdegree (i + 1) =
      s.numericGoodPrefix outdegree i +
        s.listedGoodsAt (outdegree.getD i 0) := by
  simp [numericGoodPrefix, Finset.sum_range_succ]

theorem numericBuyerPrefix_graph
    (G : ThresholdGraph n) (v : Fin n) :
    s.numericBuyerPrefix
      (graphInDegreeWords G) (graphOutDegreeWords G) v.val =
      ∑ i : Fin v,
        s.listedBuyersAt
          (G.inNeighbors (Fin.castLE v.isLt.le i)).card
          (G.outNeighbors (Fin.castLE v.isLt.le i)).card := by
  unfold numericBuyerPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  let w : Fin n := Fin.castLE v.isLt.le j
  simpa [w] using
    congrArg₂ s.listedBuyersAt
      (graphInDegreeWords_getD G w)
      (graphOutDegreeWords_getD G w)

theorem numericGoodPrefix_graph
    (G : ThresholdGraph n) (v : Fin n) :
    s.numericGoodPrefix (graphOutDegreeWords G) v.val =
      ∑ i : Fin v,
        s.listedGoodsAt
          (G.outNeighbors (Fin.castLE v.isLt.le i)).card := by
  unfold numericGoodPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  let w : Fin n := Fin.castLE v.isLt.le j
  simpa [w] using
    congrArg s.listedGoodsAt
      (graphOutDegreeWords_getD G w)

/-- The numeric buyer prefix plus local offset is the serialized row. -/
theorem buyerOffsetEquiv_eq_numericPrefix
    (G : ThresholdGraph n) (v : Fin n)
    (b : s.LocalBuyer G v) :
    ((s.buyerOffsetEquiv G) ⟨v, b⟩ : ℕ) =
      s.numericBuyerPrefix
        (graphInDegreeWords G) (graphOutDegreeWords G) v.val +
      ((s.localBuyerOffsetEquiv G v) b : ℕ) := by
  rw [s.buyerOffsetEquiv_val G v b,
    s.numericBuyerPrefix_graph G v]

/-- The numeric good prefix plus local offset is the serialized column. -/
theorem listedGoodOffsetEquiv_eq_numericPrefix
    (G : ThresholdGraph n) (v : Fin n)
    (g : s.LocalListedGood G v) :
    ((s.listedGoodOffsetEquiv G) ⟨v, g⟩ : ℕ) =
      s.numericGoodPrefix
        (graphOutDegreeWords G) v.val +
      ((s.localGoodOffsetEquiv G v) g : ℕ) := by
  rw [s.listedGoodOffsetEquiv_val G v g,
    s.numericGoodPrefix_graph G v]

end ThresholdMarketScale
end FairDivision.FE.Hardness
