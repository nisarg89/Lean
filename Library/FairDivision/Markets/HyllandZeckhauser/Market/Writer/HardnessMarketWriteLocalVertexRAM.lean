import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalVertexSetupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalFiveFieldsRAM
import Mathlib.Tactic

/-!
# Produce the five scratch descriptor blocks at one graph vertex

The graph-degree load and local population assignments are done once.
The three buyer and two good passes then produce the corresponding
logical prefixes in fixed-capacity scratch arrays.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM MarketLocalCountExpr
open MarketLocalVertexSetupRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n)

def writeLocalVertex : Com :=
  .seq (setupLocalVertex s)
    (s.writeLocalFiveFields)

def localVertexCost : ℕ :=
  14 + (buyerCountExpr s).size +
    (goodCountExpr s).size +
    s.localFiveFieldsCost G v

include hG in
theorem writeLocalVertex_run
    (B : ℕ)
    (hnB : n < B)
    (hB3 : 3 < B)
    (hNB : n * n + n + 1 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hscale : s.wireMultiplicity < B)
    (hwire : s.wireMultiplicity *
      (G.outNeighbors v).card < B)
    (hbuyerKindB : (s.buyerBlockKindWords G v).length < B)
    (hbuyerOwnerB : (s.buyerBlockOwnerWords G v).length < B)
    (hbuyerTargetB : (s.buyerBlockTargetWords G v).length < B)
    (hgoodKindB : (s.goodBlockKindWords G v).length < B)
    (hgoodOwnerB : (s.goodBlockOwnerWords G v).length < B)
    (σ : Env)
    (hbuyerKindCap : (s.buyerBlockKindWords G v).length ≤
      (σ.arrs "descriptor.buyerKind").length)
    (hbuyerOwnerCap : (s.buyerBlockOwnerWords G v).length ≤
      (σ.arrs "descriptor.buyerOwner").length)
    (hbuyerTargetCap : (s.buyerBlockTargetWords G v).length ≤
      (σ.arrs "descriptor.buyerTarget").length)
    (hgoodKindCap : (s.goodBlockKindWords G v).length ≤
      (σ.arrs "descriptor.goodKind").length)
    (hgoodOwnerCap : (s.goodBlockOwnerWords G v).length ≤
      (σ.arrs "descriptor.goodOwner").length)
    (hv : σ.vars "market.v" = v.val)
    (hin : σ.arrs "graph.indegree" =
      graphInDegreeWords G)
    (hout : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G)
    (hedges : σ.arrs "graph.edges" = graphEdgeWords G)
    (hgraphN : σ.vars "graph.n" = n) :
    ∃ τ, Run B (s.writeLocalVertex)
      σ τ (s.localVertexCost G v) ∧
      SourcePrefix "descriptor.buyerKind"
        (s.buyerBlockKindWords G v) τ ∧
      SourcePrefix "descriptor.buyerOwner"
        (s.buyerBlockOwnerWords G v) τ ∧
      SourcePrefix "descriptor.buyerTarget"
        (s.buyerBlockTargetWords G v) τ ∧
      SourcePrefix "descriptor.goodKind"
        (s.goodBlockKindWords G v) τ ∧
      SourcePrefix "descriptor.goodOwner"
        (s.goodBlockOwnerWords G v) τ ∧
      τ.arrs "graph.indegree" = graphInDegreeWords G ∧
      τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.vars "graph.n" = n ∧
      τ.vars "market.v" = v.val ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrSetup, hIn, hOut,
      hbcount, hgcount, hu, hwireCount,
      hvυ, harrυ, hinυ, houtυ⟩ :=
    setupLocalVertex_run s G hG v B
      hnB hB3 hUniform hscale hwire
      σ hv hin hout
  have hbuyerKindCapυ :
      (s.buyerBlockKindWords G v).length ≤
        (υ.arrs "descriptor.buyerKind").length := by
    rw [harrυ]
    exact hbuyerKindCap
  have hbuyerOwnerCapυ :
      (s.buyerBlockOwnerWords G v).length ≤
        (υ.arrs "descriptor.buyerOwner").length := by
    rw [harrυ]
    exact hbuyerOwnerCap
  have hbuyerTargetCapυ :
      (s.buyerBlockTargetWords G v).length ≤
        (υ.arrs "descriptor.buyerTarget").length := by
    rw [harrυ]
    exact hbuyerTargetCap
  have hgoodKindCapυ :
      (s.goodBlockKindWords G v).length ≤
        (υ.arrs "descriptor.goodKind").length := by
    rw [harrυ]
    exact hgoodKindCap
  have hgoodOwnerCapυ :
      (s.goodBlockOwnerWords G v).length ≤
        (υ.arrs "descriptor.goodOwner").length := by
    rw [harrυ]
    exact hgoodOwnerCap
  have hSetupVars : (setupLocalVertex s).wvars = (setupLocalVertex claimThreeReleaseScale).wvars := rfl
  have hFieldsArrays : s.writeLocalFiveFields.warrs = claimThreeReleaseScale.writeLocalFiveFields.warrs := rfl
  obtain ⟨τ, hrFields, hbk, hbo, hbt,
      hgk, hgo, hedgesτ, hgraphNτ,
      hvτ, _, _, hinFields, houtFields⟩ :=
    s.writeLocalFiveFields_run G hG v B
      hB3 hnB hNB hUniform hwire
      hbuyerKindB hbuyerOwnerB hbuyerTargetB
      hgoodKindB hgoodOwnerB υ
      hbuyerKindCapυ hbuyerOwnerCapυ
      hbuyerTargetCapυ hgoodKindCapυ
      hgoodOwnerCapυ hvυ hIn hOut
      hbcount hgcount hwireCount
      (by simpa [harrυ] using hedges)
      (by
        rw [hrSetup.frame_var "graph.n" (by rw [hSetupVars]; decide)]
        exact hgraphN) hu
  have hinτ : τ.arrs "graph.indegree" =
      graphInDegreeWords G := by
    rw [hrFields.frame_arr "graph.indegree" (by rw [hFieldsArrays]; decide)]
    simpa [harrυ] using hin
  have houtτ : τ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [hrFields.frame_arr "graph.outdegree" (by rw [hFieldsArrays]; decide)]
    simpa [harrυ] using hout
  refine ⟨τ, ?_, hbk, hbo, hbt,
    hgk, hgo, hinτ, houtτ,
    hedgesτ, hgraphNτ, hvτ, ?_, ?_⟩
  · simpa [writeLocalVertex, localVertexCost,
      Nat.add_assoc] using hrSetup.seq hrFields
  · exact hinFields.trans hinυ
  · exact houtFields.trans houtυ

end ThresholdMarketScale
end FairDivision.FE.Hardness
