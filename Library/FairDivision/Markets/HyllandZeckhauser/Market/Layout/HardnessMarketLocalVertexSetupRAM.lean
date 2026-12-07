import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalDegreesLoadRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalCountsAssignRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketWireRegistersRAM
import Mathlib.Tactic

/-!
# Fixed setup for one market descriptor vertex

The local role writers share one degree load, two population
assignments, and the wire-source registers. This module composes
their already costed source proofs, avoiding repeated setup in each
field pass.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalVertexSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr
open MarketLocalDegreesLoadRAM
open MarketLocalCountsAssignRAM
open MarketWireRegistersRAM

def setupLocalVertex (s : ThresholdMarketScale) : Com :=
  .seq loadLocalDegrees
    (.seq (assignLocalCounts s)
      (prepareWireRegisters s))

theorem setupLocalVertex_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n) (B : ℕ)
    (hnB : n < B) (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hscale : s.wireMultiplicity < B)
    (hwire : s.wireMultiplicity *
      (G.outNeighbors v).card < B)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hin : σ.arrs "graph.indegree" =
      graphInDegreeWords G)
    (hout : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G) :
    ∃ τ, Run B (setupLocalVertex s) σ τ
      (14 + (buyerCountExpr s).size +
        (goodCountExpr s).size) ∧
      τ.vars "market.indeg" =
        (G.inNeighbors v).card ∧
      τ.vars "market.outdeg" =
        (G.outNeighbors v).card ∧
      τ.vars "market.bcount" =
        s.listedBuyersAt
          (G.inNeighbors v).card
          (G.outNeighbors v).card ∧
      τ.vars "market.gcount" =
        s.listedGoodsAt
          (G.outNeighbors v).card ∧
      τ.vars "graph.u" = v.val ∧
      τ.vars "descriptor.wireCount" =
        s.wireMultiplicity *
          (G.outNeighbors v).card ∧
      τ.vars "market.v" = v.val ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrDegrees, hIn, hOut,
      hvυ, harrυ, hinυ, houtυ⟩ :=
    loadLocalDegrees_run G hG v B hnB hB3
      σ hv hin hout
  have hh2 : (G.inNeighbors v).card ≤ 2 :=
    hG.2.1 v
  have ho2 : (G.outNeighbors v).card ≤ 2 :=
    (hG.2.2 v).2
  obtain ⟨θ, hrCounts, hbcount, hgcount,
      hInθ, hOutθ, harrθ, hinθ, houtθ⟩ :=
    assignLocalCounts_run s B
      (G.inNeighbors v).card
      (G.outNeighbors v).card
      υ hIn hOut hh2 ho2 hUniform
  have hCountVars : (assignLocalCounts s).wvars = ["market.bcount", "market.gcount"] := rfl
  have hWireVars : (prepareWireRegisters s).wvars = ["graph.u", "descriptor.wireCount"] := rfl
  have hvθ : θ.vars "market.v" = v.val := by
    rw [hrCounts.frame_var "market.v" (by rw [hCountVars]; decide)]
    exact hvυ
  obtain ⟨τ, hrWire, hu, hwireCount,
      hvτ, hOutτ, harrτ, hinτ, houtτ⟩ :=
    prepareWireRegisters_run s G v B
      hnB hscale hwire θ hvθ hOutθ
  have hInτ : τ.vars "market.indeg" =
      (G.inNeighbors v).card := by
    rw [hrWire.frame_var "market.indeg" (by rw [hWireVars]; decide)]
    exact hInθ
  have hbcountτ : τ.vars "market.bcount" =
      s.listedBuyersAt
        (G.inNeighbors v).card
        (G.outNeighbors v).card := by
    rw [hrWire.frame_var "market.bcount" (by rw [hWireVars]; decide)]
    exact hbcount
  have hgcountτ : τ.vars "market.gcount" =
      s.listedGoodsAt (G.outNeighbors v).card := by
    rw [hrWire.frame_var "market.gcount" (by rw [hWireVars]; decide)]
    exact hgcount
  refine ⟨τ, ?_, hInτ, hOutτ,
    hbcountτ, hgcountτ, hu,
    hwireCount, hvτ, ?_, ?_, ?_⟩
  · have hCost (b g : ℕ) : 6 + ((2 + b + g) + 6) = 14 + b + g := by omega
    simpa only [setupLocalVertex, hCost] using hrDegrees.seq (hrCounts.seq hrWire)
  · exact harrτ.trans (harrθ.trans harrυ)
  · exact hinτ.trans (hinθ.trans hinυ)
  · exact houtτ.trans (houtθ.trans houtυ)

end MarketLocalVertexSetupRAM
end FairDivision.FE.Hardness
