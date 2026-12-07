import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerKindsCapacityRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerOwnersCapacityRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetsCapacityRAM
import Mathlib.Tactic

/-!
# Three local buyer descriptor fields at one graph vertex

The role-code, owner, and wire-target writers share the loaded local
counts. Cursor resets separate their passes, while each completed
fixed-capacity scratch prefix remains available for the later global
segment copies.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM
open MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n)

def writeLocalBuyerFields : Com :=
  .seq (.assign "descriptor.i" (.lit 0))
    (.seq (s.writeBuyerKinds)
      (.seq (writeBuyerOwners)
        (.seq (.assign "descriptor.i" (.lit 0))
          (s.writeBuyerTargets))))

def localBuyerFieldsCost : ℕ :=
  4 + s.buyerKindsCost G v +
    (11 * s.listedBuyersAt
      (G.inNeighbors v).card
      (G.outNeighbors v).card + 10) +
    s.buyerTargetsCost G v

include hG in
theorem writeLocalBuyerFields_run
    (B : ℕ)
    (hB3 : 3 < B)
    (hnB : n < B)
    (hNB : n * n + n + 1 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hwireB : s.wireMultiplicity *
      (G.outNeighbors v).card < B)
    (hkindB : (s.buyerBlockKindWords G v).length < B)
    (hownerB : (s.buyerBlockOwnerWords G v).length < B)
    (htargetB : (s.buyerBlockTargetWords G v).length < B)
    (σ : Env)
    (hkindCap : (s.buyerBlockKindWords G v).length ≤
      (σ.arrs "descriptor.buyerKind").length)
    (hownerCap : (s.buyerBlockOwnerWords G v).length ≤
      (σ.arrs "descriptor.buyerOwner").length)
    (htargetCap : (s.buyerBlockTargetWords G v).length ≤
      (σ.arrs "descriptor.buyerTarget").length)
    (hv : σ.vars "market.v" = v.val)
    (hin : σ.vars "market.indeg" =
      (G.inNeighbors v).card)
    (hout : σ.vars "market.outdeg" =
      (G.outNeighbors v).card)
    (hcount : σ.vars "market.bcount" =
      s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card)
    (hwireCount : σ.vars "descriptor.wireCount" =
      s.wireMultiplicity *
        (G.outNeighbors v).card)
    (hedges : σ.arrs "graph.edges" =
      graphEdgeWords G)
    (hgraphN : σ.vars "graph.n" = n)
    (hgraphU : σ.vars "graph.u" = v.val) :
    ∃ τ, Run B (s.writeLocalBuyerFields)
      σ τ (s.localBuyerFieldsCost G v) ∧
      SourcePrefix "descriptor.buyerKind"
        (s.buyerBlockKindWords G v) τ ∧
      SourcePrefix "descriptor.buyerOwner"
        (s.buyerBlockOwnerWords G v) τ ∧
      SourcePrefix "descriptor.buyerTarget"
        (s.buyerBlockTargetWords G v) τ ∧
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.vars "graph.n" = n ∧
      τ.vars "graph.u" = v.val ∧
      τ.vars "market.v" = v.val ∧
      τ.vars "market.indeg" =
        (G.inNeighbors v).card ∧
      τ.vars "market.outdeg" =
        (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let σ₁ := σ.setVar "descriptor.i" 0
  have hzero : (Expr.lit 0).evalB B σ = some 0 :=
    evalB_lit (by omega)
  have hrZero₁ : Run B
      (.assign "descriptor.i" (.lit 0))
      σ σ₁ 2 := by
    simpa [σ₁, Expr.size] using
      (Run.assign hzero)
  have hkindCap₁ :
      (s.buyerBlockKindWords G v).length ≤
        (σ₁.arrs "descriptor.buyerKind").length := by
    simpa [σ₁] using hkindCap
  obtain ⟨σ₂, hrKind, hkind₂, _,
      hin₂, hout₂, hinTape₂, houtTape₂⟩ :=
    s.writeBuyerKinds_capacity G v B
      (G.inNeighbors v).card
      (G.outNeighbors v).card
      rfl rfl hkindB σ₁ hkindCap₁
      (by simp [σ₁, Env.setVar])
      (by simpa [σ₁, Env.setVar] using hin)
      (by simpa [σ₁, Env.setVar] using hout)
      (hG.2.1 v) ((hG.2.2 v).2)
      hUniform
  have hKindArrays : s.writeBuyerKinds.warrs = List.replicate 6 "descriptor.buyerKind" := rfl
  have hKindVars : s.writeBuyerKinds.wvars = (List.replicate 6
      ["descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i"]).flatten := rfl
  have hownerCap₂ :
      (s.buyerBlockOwnerWords G v).length ≤
        (σ₂.arrs "descriptor.buyerOwner").length := by
    rw [hrKind.frame_arr "descriptor.buyerOwner"
      (by rw [hKindArrays]; decide)]
    simpa [σ₁] using hownerCap
  have hcount₂ : σ₂.vars "market.bcount" =
      s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card := by
    rw [hrKind.frame_var "market.bcount"
      (by rw [hKindVars]; decide)]
    simpa [σ₁, Env.setVar] using hcount
  have hv₂ : σ₂.vars "market.v" = v.val := by
    rw [hrKind.frame_var "market.v" (by rw [hKindVars]; decide)]
    simpa [σ₁, Env.setVar] using hv
  obtain ⟨σ₃, hrOwner, howner₃,
      _, hinTape₃, houtTape₃⟩ :=
    s.writeBuyerOwners_capacity G v B hnB
      hownerB σ₂ hownerCap₂ hcount₂ hv₂
  have hkind₃ : SourcePrefix
      "descriptor.buyerKind"
      (s.buyerBlockKindWords G v) σ₃ := by
    intro j hj
    rw [hrOwner.frame_arr "descriptor.buyerKind"
      (by decide)]
    exact hkind₂ j hj
  let σ₄ := σ₃.setVar "descriptor.i" 0
  have hrZero₂ : Run B
      (.assign "descriptor.i" (.lit 0))
      σ₃ σ₄ 2 := by
    simpa [σ₄, Expr.size] using
      (Run.assign (evalB_lit (by omega)))
  have hOwnerAndReset := hrOwner.seq hrZero₂
  have htargetCap₄ :
      (s.buyerBlockTargetWords G v).length ≤
        (σ₄.arrs "descriptor.buyerTarget").length := by
    rw [hOwnerAndReset.frame_arr "descriptor.buyerTarget"
      (by decide)]
    rw [hrKind.frame_arr "descriptor.buyerTarget"
      (by rw [hKindArrays]; decide)]
    simpa [σ₁, σ₄] using htargetCap
  have hv₄ : σ₄.vars "market.v" = v.val := by
    rw [hOwnerAndReset.frame_var "market.v" (by decide)]
    rw [hrKind.frame_var "market.v" (by rw [hKindVars]; decide)]
    simpa [σ₁, σ₄, Env.setVar] using hv
  have hin₄ : σ₄.vars "market.indeg" =
      (G.inNeighbors v).card := by
    rw [hOwnerAndReset.frame_var "market.indeg" (by decide)]
    simpa [σ₄, Env.setVar] using hin₂
  have hout₄ : σ₄.vars "market.outdeg" =
      (G.outNeighbors v).card := by
    rw [hOwnerAndReset.frame_var "market.outdeg" (by decide)]
    simpa [σ₄, Env.setVar] using hout₂
  have hwire₄ : σ₄.vars "descriptor.wireCount" =
      s.wireMultiplicity *
        (G.outNeighbors v).card := by
    rw [hOwnerAndReset.frame_var "descriptor.wireCount"
      (by decide)]
    rw [hrKind.frame_var "descriptor.wireCount"
      (by rw [hKindVars]; decide)]
    simpa [σ₁, σ₄, Env.setVar] using hwireCount
  have hedges₄ : σ₄.arrs "graph.edges" =
      graphEdgeWords G := by
    rw [hOwnerAndReset.frame_arr "graph.edges" (by decide)]
    rw [hrKind.frame_arr "graph.edges" (by rw [hKindArrays]; decide)]
    simpa [σ₁, σ₄] using hedges
  have hgraphN₄ : σ₄.vars "graph.n" = n := by
    rw [hOwnerAndReset.frame_var "graph.n" (by decide)]
    rw [hrKind.frame_var "graph.n" (by rw [hKindVars]; decide)]
    simpa [σ₁, σ₄, Env.setVar] using hgraphN
  have hgraphU₄ : σ₄.vars "graph.u" = v.val := by
    rw [hOwnerAndReset.frame_var "graph.u" (by decide)]
    rw [hrKind.frame_var "graph.u" (by rw [hKindVars]; decide)]
    simpa [σ₁, σ₄, Env.setVar] using hgraphU
  obtain ⟨τ, hrTarget, htargetτ,
      hedgesτ, hgraphNτ, hgraphUτ,
      hvτ, hinτ, houtτ, _,
      hinTapeτ, houtTapeτ⟩ :=
    s.writeBuyerTargets_capacity G hG v B
      (G.inNeighbors v).card
      (G.outNeighbors v).card
      rfl rfl hB3 hNB htargetB hwireB
      σ₄ htargetCap₄
      (by simp [σ₄, Env.setVar])
      hv₄ hin₄ hout₄ hwire₄
      hedges₄ hgraphN₄ hgraphU₄
      (hG.2.1 v) ((hG.2.2 v).2)
      hUniform
  have hTargetArrays : s.writeBuyerTargets.warrs = List.replicate 6 "descriptor.buyerTarget" := rfl
  have hkindτ : SourcePrefix
      "descriptor.buyerKind"
      (s.buyerBlockKindWords G v) τ := by
    intro j hj
    rw [hrTarget.frame_arr "descriptor.buyerKind"
      (by rw [hTargetArrays]; decide)]
    simpa [σ₄] using hkind₃ j hj
  have hownerτ : SourcePrefix
      "descriptor.buyerOwner"
      (s.buyerBlockOwnerWords G v) τ := by
    intro j hj
    rw [hrTarget.frame_arr "descriptor.buyerOwner"
      (by rw [hTargetArrays]; decide)]
    simpa [σ₄] using howner₃ j hj
  refine ⟨τ, ?_, hkindτ, hownerτ,
    htargetτ, hedgesτ, hgraphNτ,
    hgraphUτ, hvτ, hinτ, houtτ,
    ?_, ?_⟩
  · have h := hrZero₁.seq
      (hrKind.seq (hrOwner.seq
        (hrZero₂.seq hrTarget)))
    convert h using 1 <;> simp only [writeLocalBuyerFields, localBuyerFieldsCost] <;> omega
  · exact hinTapeτ.trans
      ((hrZero₂.frame_inp (by decide)).trans
        (hinTape₃.trans
          (hinTape₂.trans
            (hrZero₁.frame_inp (by decide)))))
  · exact houtTapeτ.trans
      ((hrZero₂.out_eq (by decide)).trans
        (houtTape₃.trans
          (houtTape₂.trans
            (hrZero₁.out_eq (by decide)))))

end ThresholdMarketScale
end FairDivision.FE.Hardness
