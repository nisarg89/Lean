import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalBuyerFieldsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalGoodFieldsRAM
import Mathlib.Tactic

/-!
# All five local market descriptor fields

One vertex contributes three buyer fields and two listed-good fields.
The fixed local sequence retains every completed logical scratch
prefix and preserves the graph words needed at the next vertex.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n)

def writeLocalFiveFields : Com :=
  .seq (s.writeLocalBuyerFields)
    (s.writeLocalGoodFields)

def localFiveFieldsCost : ℕ :=
  s.localBuyerFieldsCost G v +
    s.localGoodFieldsCost G v

include hG in
theorem writeLocalFiveFields_run
    (B : ℕ)
    (hB3 : 3 < B)
    (hnB : n < B)
    (hNB : n * n + n + 1 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hwireB : s.wireMultiplicity *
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
    (hin : σ.vars "market.indeg" =
      (G.inNeighbors v).card)
    (hout : σ.vars "market.outdeg" =
      (G.outNeighbors v).card)
    (hbuyerCount : σ.vars "market.bcount" =
      s.listedBuyersAt
        (G.inNeighbors v).card
        (G.outNeighbors v).card)
    (hgoodCount : σ.vars "market.gcount" =
      s.listedGoodsAt (G.outNeighbors v).card)
    (hwireCount : σ.vars "descriptor.wireCount" =
      s.wireMultiplicity *
        (G.outNeighbors v).card)
    (hedges : σ.arrs "graph.edges" = graphEdgeWords G)
    (hgraphN : σ.vars "graph.n" = n)
    (hgraphU : σ.vars "graph.u" = v.val) :
    ∃ τ, Run B (s.writeLocalFiveFields)
      σ τ (s.localFiveFieldsCost G v) ∧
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
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.vars "graph.n" = n ∧
      τ.vars "market.v" = v.val ∧
      τ.vars "market.indeg" =
        (G.inNeighbors v).card ∧
      τ.vars "market.outdeg" =
        (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrBuyer, hbkυ, hboυ,
      hbtυ, hedgesυ, hgraphNυ,
      _, hvυ, hinυ, houtυ,
      hinTapeυ, houtTapeυ⟩ :=
    s.writeLocalBuyerFields_run G hG v B
      hB3 hnB hNB hUniform hwireB
      hbuyerKindB hbuyerOwnerB hbuyerTargetB
      σ hbuyerKindCap hbuyerOwnerCap
      hbuyerTargetCap hv hin hout hbuyerCount
      hwireCount hedges hgraphN hgraphU
  have hBuyerArrays : s.writeLocalBuyerFields.warrs = claimThreeReleaseScale.writeLocalBuyerFields.warrs := rfl
  have hBuyerVars : s.writeLocalBuyerFields.wvars = claimThreeReleaseScale.writeLocalBuyerFields.wvars := rfl
  have hgoodKindCapυ :
      (s.goodBlockKindWords G v).length ≤
        (υ.arrs "descriptor.goodKind").length := by
    rw [hrBuyer.frame_arr "descriptor.goodKind"
      (by rw [hBuyerArrays]; decide)]
    exact hgoodKindCap
  have hgoodOwnerCapυ :
      (s.goodBlockOwnerWords G v).length ≤
        (υ.arrs "descriptor.goodOwner").length := by
    rw [hrBuyer.frame_arr "descriptor.goodOwner"
      (by rw [hBuyerArrays]; decide)]
    exact hgoodOwnerCap
  have hgoodCountυ : υ.vars "market.gcount" =
      s.listedGoodsAt (G.outNeighbors v).card := by
    rw [hrBuyer.frame_var "market.gcount"
      (by rw [hBuyerVars]; decide)]
    exact hgoodCount
  obtain ⟨τ, hrGood, hgkτ, hgoτ,
      hvτ, hinτ, houtτ,
      hinTapeτ, houtTapeτ⟩ :=
    s.writeLocalGoodFields_run G v hG B
      hB3 hnB hUniform hgoodKindB hgoodOwnerB
      υ hgoodKindCapυ hgoodOwnerCapυ
      hvυ hinυ houtυ hgoodCountυ
  have hGoodArrays : s.writeLocalGoodFields.warrs = claimThreeReleaseScale.writeLocalGoodFields.warrs := rfl
  have hGoodVars : s.writeLocalGoodFields.wvars = claimThreeReleaseScale.writeLocalGoodFields.wvars := rfl
  have hbkτ : SourcePrefix
      "descriptor.buyerKind"
      (s.buyerBlockKindWords G v) τ := by
    intro j hj
    rw [hrGood.frame_arr "descriptor.buyerKind"
      (by rw [hGoodArrays]; decide)]
    exact hbkυ j hj
  have hboτ : SourcePrefix
      "descriptor.buyerOwner"
      (s.buyerBlockOwnerWords G v) τ := by
    intro j hj
    rw [hrGood.frame_arr "descriptor.buyerOwner"
      (by rw [hGoodArrays]; decide)]
    exact hboυ j hj
  have hbtτ : SourcePrefix
      "descriptor.buyerTarget"
      (s.buyerBlockTargetWords G v) τ := by
    intro j hj
    rw [hrGood.frame_arr "descriptor.buyerTarget"
      (by rw [hGoodArrays]; decide)]
    exact hbtυ j hj
  have hedgesτ : τ.arrs "graph.edges" =
      graphEdgeWords G := by
    rw [hrGood.frame_arr "graph.edges" (by rw [hGoodArrays]; decide)]
    exact hedgesυ
  have hgraphNτ : τ.vars "graph.n" = n := by
    rw [hrGood.frame_var "graph.n" (by rw [hGoodVars]; decide)]
    exact hgraphNυ
  refine ⟨τ, ?_, hbkτ, hboτ,
    hbtτ, hgkτ, hgoτ, hedgesτ,
    hgraphNτ, hvτ, hinτ, houtτ,
    ?_, ?_⟩
  · simpa [writeLocalFiveFields,
      localFiveFieldsCost] using
      hrBuyer.seq hrGood
  · exact hinTapeτ.trans hinTapeυ
  · exact houtTapeτ.trans houtTapeυ

end ThresholdMarketScale
end FairDivision.FE.Hardness
