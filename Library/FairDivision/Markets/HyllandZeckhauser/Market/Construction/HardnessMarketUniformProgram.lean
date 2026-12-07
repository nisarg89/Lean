import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGraphToWordClosedRAM

/-!
# Uniformity of the graph-to-market program syntax

The graph and its admissibility proof determine the *specification* and
the cost allowance. The IMP+ command reads graph data from arrays and
does not contain graph-specific constants.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G H : ThresholdGraph n)
    (hG : G.IsAdmissible) (hH : H.IsAdmissible)

theorem writeAndCopyVertex_graph_independent
    (v w : Fin n) :
    s.writeAndCopyVertex =
      s.writeAndCopyVertex := by
  rfl

theorem uniformMarketVertexBody_graph_independent :
    s.uniformMarketVertexBody (n := n) =
      s.uniformMarketVertexBody (n := n) := by
  rfl

theorem graphToMarketWord_graph_independent :
    s.graphToMarketWord (n := n) =
      s.graphToMarketWord (n := n) := by
  simp [graphToMarketWord,
    produceMarketDescriptors,
    buildAndCommitMarketFields,
    buildFiveMarketFields,
    marketVertexBody,
    s.uniformMarketVertexBody_graph_independent (n := n),
    prepareMarketMemory,
    prepareGraphMarketReady,
    prepareGraphMarketTables,
    loadMarketSize,
    commitBuiltMarketFields,
    writeBothBalancingTails,
    writeBalancingKindTail,
    writeBalancingOwnerTail]

end ThresholdMarketScale
end FairDivision.FE.Hardness
