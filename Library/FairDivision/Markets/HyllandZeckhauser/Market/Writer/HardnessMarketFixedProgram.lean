import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketReadBitGraphAndEmitRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketUniformProgram
import Mathlib.Tactic

/-!
# One graph-independent FE market reduction program

The physical graph-to-market command reads the dimension and all graph
edges from its input. Source graph data and the dimension appear only
in its proof contract. A canonical one-vertex graph therefore supplies
one fixed command for every admissible input dimension.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp

/-- A canonical nonempty graph used only to choose the program syntax. -/
def singletonLoopGraph : ThresholdGraph 1 :=
  ⟨fun _ _ => true⟩

theorem singletonLoopGraph_admissible :
    singletonLoopGraph.IsAdmissible := by
  refine ⟨by decide, ?_, ?_⟩ <;> intro v <;> fin_cases v <;> decide

variable (s : ThresholdMarketScale)

/-- The command has no embedded input graph or dimension. -/
def marketReductionProgram : Com :=
  s.readBitGraphAndEmitMarket (n := 1)

/-- Local descriptor commands read their graph data from arrays and
their dimension from registers. -/
theorem writeAndCopyVertex_cross_dimension
    {n m : ℕ}
    (G : ThresholdGraph n) (H : ThresholdGraph m)
    (hG : G.IsAdmissible) (hH : H.IsAdmissible)
    (v : Fin n) (w : Fin m) :
    s.writeAndCopyVertex =
      s.writeAndCopyVertex := by
  rfl

theorem uniformMarketVertexBody_cross_dimension
    {n m : ℕ}
    (G : ThresholdGraph n) (H : ThresholdGraph m)
    (hG : G.IsAdmissible) (hH : H.IsAdmissible) :
    s.uniformMarketVertexBody (n := n) =
      s.uniformMarketVertexBody (n := m) := by
  have hn : 0 < n := hG.1
  have hm : 0 < m := hH.1
  simpa [uniformMarketVertexBody, hn, hm] using
    s.writeAndCopyVertex_cross_dimension G H hG hH
      ⟨0, hn⟩ ⟨0, hm⟩

theorem graphToMarketWord_cross_dimension
    {n m : ℕ}
    (G : ThresholdGraph n) (H : ThresholdGraph m)
    (hG : G.IsAdmissible) (hH : H.IsAdmissible) :
    s.graphToMarketWord (n := n) = s.graphToMarketWord (n := m) := by
  simp [graphToMarketWord,
    produceMarketDescriptors,
    buildAndCommitMarketFields,
    buildFiveMarketFields,
    marketVertexBody,
    s.uniformMarketVertexBody_cross_dimension
      G H hG hH,
    prepareMarketMemory,
    prepareGraphMarketReady,
    prepareGraphMarketTables,
    loadMarketSize,
    commitBuiltMarketFields,
    writeBothBalancingTails,
    writeBalancingKindTail,
    writeBalancingOwnerTail]

theorem readBitGraphAndEmitMarket_cross_dimension
    {n m : ℕ}
    (G : ThresholdGraph n) (H : ThresholdGraph m)
    (hG : G.IsAdmissible) (hH : H.IsAdmissible) :
    s.readBitGraphAndEmitMarket (n := n) =
      s.readBitGraphAndEmitMarket (n := m) := by
  simp [readBitGraphAndEmitMarket,
    readGraphAndEmitMarket,
    GraphEdgeReadLoopRAM.readGraphEdges,
    s.graphToMarketWord_cross_dimension G H hG hH]

theorem marketReductionProgram_eq
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    s.marketReductionProgram =
      s.readBitGraphAndEmitMarket (n := n) := by
  exact (s.readBitGraphAndEmitMarket_cross_dimension
    singletonLoopGraph G singletonLoopGraph_admissible hG)

end ThresholdMarketScale
end FairDivision.FE.Hardness
