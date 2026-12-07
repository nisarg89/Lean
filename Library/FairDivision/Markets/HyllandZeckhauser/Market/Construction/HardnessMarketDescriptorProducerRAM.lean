import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketInitialMemoryRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBuildAndCommitRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketPerVertexBounds
import Mathlib.Tactic

/-!
# Graph input to exact short market descriptors

The graph preprocessor, five-field vertex loop, balancing-good suffix,
and semantic commit form one fixed IMP+ descriptor producer. This is
the short-array boundary for the rectangular valuation writer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def produceMarketDescriptors : Com :=
  .seq (s.prepareMarketMemory)
    (s.buildAndCommitMarketFields (n := n))

theorem produceMarketDescriptors_spec
    (B : ℕ)
    (hGraphB : n * n + n + 1 < B)
    (hB5 : 5 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hscale : s.wireMultiplicity < B)
    (hwire : ∀ v : Fin n,
      s.wireMultiplicity * (G.outNeighbors v).card < B)
    (hbuyerKind : ∀ w ∈ s.buyerKindWords G, w < B)
    (hbuyerOwner : ∀ w ∈ s.buyerOwnerWords G, w < B)
    (hbuyerTarget : ∀ w ∈ s.buyerTargetWords G, w < B)
    (hgoodKind : ∀ w ∈ s.goodKindWords G hG, w < B)
    (hgoodOwner : ∀ w ∈ s.goodOwnerWords G hG, w < B) :
    Spec B
      (fun σ =>
        s.GraphMarketReadyInput G σ ∧
        s.MarketScratchCapacities G σ ∧
        s.MarketGlobalArrayLengths G σ)
      (s.produceMarketDescriptors (n := n))
      (fun _ τ =>
        s.ShortDescriptorArrays G hG τ ∧
        s.GlobalShortDescriptorArrays G hG τ ∧
        τ.vars "market.size" = s.marketSize G)
      (((graphMarketTablesCost s n +
        (12 * (n * n) + 10)) + 3) +
        (((s.marketVertexUniformCost G + 4) * n + 6) +
          (22 * s.balancingGoodsCount G + 22 +
            5 * (12 * s.marketSize G + 6)))) := by
  rcases s.globalBlockFields_eq_semanticFields G hG with
    ⟨hbkEq, hboEq, hbtEq, hgkEq, hgoEq⟩
  rcases s.globalBlockFields_lengths G hG with
    ⟨hbkLength, hboLength, hbtLength,
      hgkLength, hgoLength⟩
  have hbkGlobalB : (s.buyerKindBlocksWords G).length < B := by
    rw [hbkLength]; exact hmarketB
  have hboGlobalB : (s.buyerOwnerBlocksWords G).length < B := by
    rw [hboLength]; exact hmarketB
  have hbtGlobalB : (s.buyerTargetBlocksWords G).length < B := by
    rw [hbtLength]; exact hmarketB
  have hgkGlobalB : (s.goodKindBlocksWords G).length < B := by
    rw [hgkLength]; exact hmarketB
  have hgoGlobalB : (s.goodOwnerBlocksWords G).length < B := by
    rw [hgoLength]; exact hmarketB
  have hvertex : s.MarketPerVertexBounds G B
      (s.marketVertexUniformCost G) :=
    s.marketPerVertexBounds_of_global G hG B
      hmarketB hwire
      (by simpa [hbkEq] using hbuyerKind)
      (by simpa [hboEq] using hbuyerOwner)
      (by simpa [hbtEq] using hbuyerTarget)
      (by simpa [hgkEq] using hgoodKind)
      (by simpa [hgoEq] using hgoodOwner)
  intro σ hσ
  obtain ⟨υ, hrPrep, hmem,
      hglobalLengths⟩ :=
    (s.prepareMarketMemory_spec G hG B
      hGraphB (by omega) hUniform hmarketB)
      σ hσ
  rcases hglobalLengths with
    ⟨hlbk, hlbo, hlbt, hlgk, hlgo⟩
  obtain ⟨τ, hrBuild, hshort, hglobal⟩ :=
    (s.buildAndCommitMarketFields_spec G hG B (s.marketVertexUniformCost G)
      (by omega) (by omega) hB5 hGraphB
      hUniform hmarketB hscale
      hbkGlobalB hboGlobalB hbtGlobalB
      hgkGlobalB hgoGlobalB hvertex
      hbuyerKind hbuyerOwner hbuyerTarget
      hgoodKind hgoodOwner) υ
      ⟨hmem, hlbk, hlbo, hlbt, hlgk, hlgo⟩
  have hsizeυ : υ.vars "market.size" =
      s.marketSize G := by
    rcases hmem with
      ⟨_, _, _, _, _, _, _, _, _, hsize, _⟩
    exact hsize
  have hsizeτ : τ.vars "market.size" =
      s.marketSize G := by
    have hLocal : "market.size" ∉ (s.uniformMarketVertexBody (n := n)).wvars := by
      unfold uniformMarketVertexBody
      split
      · change "market.size" ∉ claimThreeReleaseScale.writeAndCopyVertex.wvars
        decide
      · decide
    have hCommit : "market.size" ∉ commitBuiltMarketFields.wvars := by decide
    rw [hrBuild.frame_var "market.size" (by
      simp [buildAndCommitMarketFields, buildFiveMarketFields, marketVertexBody,
        Com.wvars, hLocal, hCommit])]
    exact hsizeυ
  exact ⟨τ, hrPrep.seq hrBuild, hshort, hglobal, hsizeτ⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
