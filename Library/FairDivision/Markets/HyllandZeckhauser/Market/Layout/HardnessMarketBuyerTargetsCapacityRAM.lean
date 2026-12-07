import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketScratchCapacity
import Mathlib.Tactic

/-!
# Buyer-target writer on a uniform physical scratch array

The five constant target groups and wire-neighbor scan write the
logical buyer-target prefix while using one physical array of market
size. Array-extension replay preserves the original graph-edge reads,
cost, and scalar postconditions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM MarketScratchCapacity
open MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n)

include hG in
theorem writeBuyerTargets_capacity
    (B h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card)
    (hB : 3 < B)
    (hNB : n * n + n + 1 < B)
    (hN : (s.buyerBlockTargetWords G v).length < B)
    (hwireB : s.wireMultiplicity *
      (G.outNeighbors v).card < B)
    (σ : Env)
    (hcapacity :
      (s.buyerBlockTargetWords G v).length ≤
        (σ.arrs "descriptor.buyerTarget").length)
    (hcursor : σ.vars "descriptor.i" = 0)
    (hvertex : σ.vars "market.v" = v.val)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hwireCount : σ.vars "descriptor.wireCount" =
      s.wireMultiplicity * (G.outNeighbors v).card)
    (hedges : σ.arrs "graph.edges" = graphEdgeWords G)
    (hgraphN : σ.vars "graph.n" = n)
    (hgraphU : σ.vars "graph.u" = v.val)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B) :
    ∃ τ, Run B (s.writeBuyerTargets)
      σ τ (s.buyerTargetsCost G v) ∧
      SourcePrefix "descriptor.buyerTarget"
        (s.buyerBlockTargetWords G v) τ ∧
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.vars "graph.n" = n ∧
      τ.vars "graph.u" = v.val ∧
      τ.vars "market.v" = v.val ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.vars "descriptor.wireCount" =
        s.wireMultiplicity *
          (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let target := s.buyerBlockTargetWords G v
  let small := truncateScratch σ
    "descriptor.buyerTarget" target.length
  have hlen :
      (small.arrs "descriptor.buyerTarget").length =
        target.length :=
    truncateScratch_length σ
      "descriptor.buyerTarget" target.length hcapacity
  obtain ⟨small', hrSmall, htarget,
      hedges', hn', hu', hv', hh', ho',
      hwire', hin', hout'⟩ :=
    s.writeBuyerTargets_run G hG v B h o
      hh ho hB hNB hN hwireB small
      hlen
      (by simpa [small, truncateScratch] using hcursor)
      (by simpa [small, truncateScratch] using hvertex)
      (by simpa [small, truncateScratch] using hdegreeIn)
      (by simpa [small, truncateScratch] using hdegreeOut)
      (by simpa [small, truncateScratch] using hwireCount)
      (by simpa [small, truncateScratch_other_array]
        using hedges)
      (by simpa [small, truncateScratch] using hgraphN)
      (by simpa [small, truncateScratch] using hgraphU)
      hh2 ho2 hUniform
  obtain ⟨τ, hrLarge, hExt⟩ :=
    FairDivision.FE.sparseRun_extend_arrays
      hrSmall (truncateScratch_extension σ
        "descriptor.buyerTarget" target.length)
  obtain ⟨extra, harray⟩ :=
    hExt.2.2.2 "descriptor.buyerTarget"
  have hsource : SourcePrefix
      "descriptor.buyerTarget" target τ := by
    exact sourcePrefix_of_extended_result
      "descriptor.buyerTarget" target extra τ
      (by simpa [target, htarget] using harray)
  have hgraphEdges : τ.arrs "graph.edges" =
      graphEdgeWords G := by
    rw [hrLarge.frame_arr "graph.edges" (by
      change "graph.edges" ∉ ["descriptor.buyerTarget", "descriptor.buyerTarget",
        "descriptor.buyerTarget", "descriptor.buyerTarget", "descriptor.buyerTarget",
        "descriptor.buyerTarget"]
      decide)]
    exact hedges
  refine ⟨τ, hrLarge, hsource,
    hgraphEdges, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← hExt.1]
    exact hn'
  · rw [← hExt.1]
    exact hu'
  · rw [← hExt.1]
    exact hv'
  · rw [← hExt.1]
    exact hh'
  · rw [← hExt.1]
    exact ho'
  · rw [← hExt.1]
    exact hwire'
  · rw [← hExt.2.1]
    simpa [small, truncateScratch] using hin'
  · rw [← hExt.2.2.1]
    simpa [small, truncateScratch] using hout'

end ThresholdMarketScale
end FairDivision.FE.Hardness
