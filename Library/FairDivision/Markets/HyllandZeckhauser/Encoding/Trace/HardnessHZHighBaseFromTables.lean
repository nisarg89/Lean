import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphToMarketTablesRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetVertexLoopRAM

/-!
# High-good block starts from the already built market prefix tables

The market serializer has already computed each vertex's global listed-good
block start and its outgoing degree. The HZ answer decoder's high-good
block starts are that prefix plus the low and middle local group sizes.
Since admissible outgoing degrees are one or two, the RAM program uses
two fixed literal offsets and one degree test.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The fixed local offset of the high-good group for a degree-one or
degree-two source vertex. -/
def localHighOffset (o : ℕ) : ℕ :=
  s.lowGoods o + s.middleGoods o

/-- The two graph-derived arrays already prepared for the market writer
determine the exact high-good block base used in the answer decoder. -/
theorem highBase_from_market_tables (v : Fin n) :
    (s.goodBlockPrefixWords G).getD v.val 0 +
      s.localHighOffset
        ((graphOutDegreeWords G).getD v.val 0) =
      s.highGoodOffsetBase G v := by
  rw [s.goodBlockPrefixWords_at G v,
    graphOutDegreeWords_getD G v,
    s.numericGoodPrefix_graph G v]
  simp only [localHighOffset, highGoodOffsetBase, Nat.add_assoc]

include hG in
/-- The outgoing-degree promise reduces the local high offset to exactly
one of the two fixed literals used by the RAM branch. -/
theorem localHighOffset_degree_cases (v : Fin n) :
    (G.outNeighbors v).card = 1 ∨
      (G.outNeighbors v).card = 2 := by
  have hdegree := (hG.2.2 v)
  omega

/-- The target high-base array has one cell per source vertex. -/
theorem highBlockBaseArray_length :
    (s.highBlockBaseArray G).length = n := by
  simp [highBlockBaseArray]

/-- The target cell is the manuscript's exact global high-good offset. -/
theorem highBlockBaseArray_at (v : Fin n) :
    (s.highBlockBaseArray G)[v.val]'(by
      simpa [s.highBlockBaseArray_length G]
        using v.isLt) =
      s.highGoodOffsetBase G v := by
  simp [highBlockBaseArray]

end ThresholdMarketScale
end FairDivision.FE.Hardness
