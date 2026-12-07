import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetsHeadRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketWireTargetsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetsTailRAM
import Mathlib.Tactic

/-!
# Complete local buyer-target array

Three constant groups, the ordered wire-neighbor scan, and two final
constant groups fill every target word of one source vertex's buyer
block.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n)

def writeBuyerTargets : Com :=
  .seq (s.writeBuyerTargetsHead)
    (.seq writeWireTargets
      (s.writeBuyerTargetsTail))

def buyerTargetsCost : ℕ :=
  s.buyerTargetsHeadCost G v +
  ((wireTargetStepCost n + 4) *
    (s.wireMultiplicity * (G.outNeighbors v).card) + 6) +
  s.buyerTargetsTailCost G v

include hG in
theorem writeBuyerTargets_run
    (B h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card)
    (hB : 3 < B)
    (hNB : n * n + n + 1 < B)
    (hN : (s.buyerBlockTargetWords G v).length < B)
    (hwireB : s.wireMultiplicity *
      (G.outNeighbors v).card < B)
    (σ : Env)
    (harr : (σ.arrs "descriptor.buyerTarget").length =
      (s.buyerBlockTargetWords G v).length)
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
      τ.arrs "descriptor.buyerTarget" =
        s.buyerBlockTargetWords G v ∧
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.vars "graph.n" = n ∧
      τ.vars "graph.u" = v.val ∧
      τ.vars "market.v" = v.val ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.vars "descriptor.wireCount" =
        s.wireMultiplicity * (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrHead, hprefixHead,
    hcursorHead, hdegreeInHead,
    hdegreeOutHead, hinHead, houtHead⟩ :=
    s.writeBuyerTargetsHead_run G v B h o
      hh ho (by omega) hN σ harr
      hcursor hvertex hdegreeIn hdegreeOut
      hh2 ho2 hUniform
  have hHeadVars : s.writeBuyerTargetsHead.wvars =
      ["descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i",
       "descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i",
       "descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i"] := rfl
  have hHeadArrays : s.writeBuyerTargetsHead.warrs =
      ["descriptor.buyerTarget", "descriptor.buyerTarget", "descriptor.buyerTarget"] := rfl
  have hwireCountHead :
      υ.vars "descriptor.wireCount" =
        s.wireMultiplicity *
          (G.outNeighbors v).card := by
    rw [hrHead.frame_var "descriptor.wireCount"
      (by rw [hHeadVars]; decide)]
    exact hwireCount
  have hedgesHead : υ.arrs "graph.edges" =
      graphEdgeWords G := by
    rw [hrHead.frame_arr "graph.edges" (by rw [hHeadArrays]; decide)]
    exact hedges
  have hgraphNHead : υ.vars "graph.n" = n := by
    rw [hrHead.frame_var "graph.n" (by rw [hHeadVars]; decide)]
    exact hgraphN
  have hgraphUHead : υ.vars "graph.u" = v.val := by
    rw [hrHead.frame_var "graph.u" (by rw [hHeadVars]; decide)]
    exact hgraphU
  have hvertexHead : υ.vars "market.v" = v.val := by
    rw [hrHead.frame_var "market.v" (by rw [hHeadVars]; decide)]
    exact hvertex
  obtain ⟨θ, hrWire, hprefixWire,
    hcursorWire, hedgesWire, hgraphNWire,
    hgraphUWire, hdegreeOutWire,
    hinWire, houtWire⟩ :=
    (s.writeWireTargets_spec G hG v B
      hB hNB hN hwireB) υ
      ⟨hprefixHead, hcursorHead,
        hwireCountHead, hedgesHead,
        hgraphNHead, hgraphUHead,
        by simpa [ho] using hdegreeOutHead⟩
  have hWireEnd : s.buyerGroupStart G v .wire +
      s.wireMultiplicity * (G.outNeighbors v).card =
      s.buyerGroupStart G v .floorAnchor := by
    simpa only [buyerGroupSize] using s.buyerGroupEnd_wire G v
  have hprefixTail : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (θ.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v .floorAnchor) := by
    simpa only [hWireEnd] using
      hprefixWire
  have hcursorTail : θ.vars "descriptor.i" =
      s.buyerGroupStart G v .floorAnchor := by
    simpa only [hWireEnd] using
      hcursorWire
  have hvertexWire : θ.vars "market.v" = v.val := by
    rw [hrWire.frame_var "market.v" (by decide)]
    exact hvertexHead
  have hdegreeInWire : θ.vars "market.indeg" = h := by
    rw [hrWire.frame_var "market.indeg" (by decide)]
    exact hdegreeInHead
  obtain ⟨τ, hrTail, htarget,
    _, hdegreeInTail, hdegreeOutTail,
    hinTail, houtTail⟩ :=
    s.writeBuyerTargetsTail_run G v B h o
      hh ho (by omega) hN θ
      hprefixTail hcursorTail hvertexWire
      hdegreeInWire (by simpa [ho] using
        hdegreeOutWire)
      hh2 ho2 hUniform
  have hTailVars : s.writeBuyerTargetsTail.wvars =
      ["descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i",
       "descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i"] := rfl
  have hTailArrays : s.writeBuyerTargetsTail.warrs =
      ["descriptor.buyerTarget", "descriptor.buyerTarget"] := rfl
  have hedgesTail : τ.arrs "graph.edges" =
      graphEdgeWords G := by
    rw [hrTail.frame_arr "graph.edges" (by rw [hTailArrays]; decide)]
    exact hedgesWire
  have hgraphNTail : τ.vars "graph.n" = n := by
    rw [hrTail.frame_var "graph.n" (by rw [hTailVars]; decide)]
    exact hgraphNWire
  have hgraphUTail : τ.vars "graph.u" = v.val := by
    rw [hrTail.frame_var "graph.u" (by rw [hTailVars]; decide)]
    exact hgraphUWire
  have hvertexTail : τ.vars "market.v" = v.val := by
    rw [hrTail.frame_var "market.v" (by rw [hTailVars]; decide)]
    exact hvertexWire
  have hwireCountTail : τ.vars "descriptor.wireCount" =
      s.wireMultiplicity *
        (G.outNeighbors v).card := by
    rw [hrTail.frame_var "descriptor.wireCount"
      (by rw [hTailVars]; decide)]
    rw [hrWire.frame_var "descriptor.wireCount"
      (by decide)]
    exact hwireCountHead
  refine ⟨τ, ?_, htarget, hedgesTail,
    hgraphNTail, hgraphUTail, hvertexTail,
    hdegreeInTail, hdegreeOutTail,
    hwireCountTail, ?_, ?_⟩
  · simpa [writeBuyerTargets, buyerTargetsCost,
      Nat.add_assoc] using
      hrHead.seq (hrWire.seq hrTail)
  · exact hinTail.trans
      (hinWire.trans hinHead)
  · exact houtTail.trans
      (houtWire.trans houtHead)

end ThresholdMarketScale
end FairDivision.FE.Hardness
