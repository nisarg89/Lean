import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalLoopInvariant
import Mathlib.Tactic

/-!
# Costed global market loop step

For each source vertex, the body fills five local scratch prefixes,
copies their blocks to the global fields, and advances the shared
vertex cursor. The fixed-size scratch and graph frame are carried to
the next iteration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketBlockPrefixWords MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def marketVertexBody : Com :=
  .seq (s.uniformMarketVertexBody (n := n))
    (.assign "market.v"
      (.add (.var "market.v") (.lit 1)))

def MarketPerVertexBounds (B K : ℕ) : Prop :=
  ∀ v : Fin n,
    s.wireMultiplicity * (G.outNeighbors v).card < B ∧
    (s.buyerBlockKindWords G v).length < B ∧
    (s.buyerBlockOwnerWords G v).length < B ∧
    (s.buyerBlockTargetWords G v).length < B ∧
    (s.goodBlockKindWords G v).length < B ∧
    (s.goodBlockOwnerWords G v).length < B ∧
    (s.buyerBlockKindWords G v).length ≤ s.marketSize G ∧
    (s.buyerBlockOwnerWords G v).length ≤ s.marketSize G ∧
    (s.buyerBlockTargetWords G v).length ≤ s.marketSize G ∧
    (s.goodBlockKindWords G v).length ≤ s.marketSize G ∧
    (s.goodBlockOwnerWords G v).length ≤ s.marketSize G ∧
    (∀ w ∈ s.buyerBlockKindWords G v, w < B) ∧
    (∀ w ∈ s.buyerBlockOwnerWords G v, w < B) ∧
    (∀ w ∈ s.buyerBlockTargetWords G v, w < B) ∧
    (∀ w ∈ s.goodBlockKindWords G v, w < B) ∧
    (∀ w ∈ s.goodBlockOwnerWords G v, w < B) ∧
    s.writeAndCopyVertexCost G v + 4 ≤ K

include hG in
theorem marketVertexBody_spec
    (B K : ℕ)
    (hnB : n + 1 < B)
    (hB3 : 3 < B)
    (hNB : n * n + n + 1 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hscale : s.wireMultiplicity < B)
    (hbkGlobalB : (s.buyerKindBlocksWords G).length < B)
    (hboGlobalB : (s.buyerOwnerBlocksWords G).length < B)
    (hbtGlobalB : (s.buyerTargetBlocksWords G).length < B)
    (hgkGlobalB : (s.goodKindBlocksWords G).length < B)
    (hgoGlobalB : (s.goodOwnerBlocksWords G).length < B)
    (hvertex : s.MarketPerVertexBounds G B K) :
    Spec B
      (fun ρ => s.MarketFiveLoopInvariant G ρ ∧
        ρ.vars "market.v" < n)
      (s.marketVertexBody (n := n))
      (fun ρ τ =>
        s.MarketFiveLoopInvariant G τ ∧
        τ.vars "market.v" =
          ρ.vars "market.v" + 1)
      K := by
  intro ρ ⟨⟨hprefix, hvle, hmem⟩, hlt⟩
  let v : Fin n := ⟨ρ.vars "market.v", hlt⟩
  rcases hvertex v with
    ⟨hwire, hbkLocalB, hboLocalB, hbtLocalB,
      hgkLocalB, hgoLocalB,
      hbkCap, hboCap, hbtCap, hgkCap, hgoCap,
      hbkWords, hboWords, hbtWords,
      hgkWords, hgoWords, hK⟩
  rcases hmem with
    ⟨hin, hout, hedges, hgraphN,
      hbuyerPrefixArray, hbuyerLocalArray,
      hgoodPrefixArray, hgoodLocalArray,
      hcount, hsize, hscratch⟩
  rcases hscratch with
    ⟨hbkScratch, hboScratch, hbtScratch,
      hgkScratch, hgoScratch⟩
  rcases hprefix with
    ⟨hbkPrefix, hboPrefix, hbtPrefix,
      hgkPrefix, hgoPrefix⟩
  obtain ⟨υ, hrVertex, hbkυ, hboυ, hbtυ,
      hgkυ, hgoυ, hvυ,
      hinυ, houtυ, hedgesυ, hgraphNυ,
      hbuyerPrefixυ, hbuyerLocalυ,
      hgoodPrefixυ, hgoodLocalυ,
      hinTapeυ, houtTapeυ⟩ :=
    s.writeAndCopyVertex_run G hG v B
      hnB hB3 hNB hUniform hmarketB hscale
      hwire hbkLocalB hboLocalB hbtLocalB
      hgkLocalB hgoLocalB
      hbkGlobalB hboGlobalB hbtGlobalB
      hgkGlobalB hgoGlobalB
      hbkWords hboWords hbtWords
      hgkWords hgoWords ρ
      (by rw [hbkScratch]; exact hbkCap)
      (by rw [hboScratch]; exact hboCap)
      (by rw [hbtScratch]; exact hbtCap)
      (by rw [hgkScratch]; exact hgkCap)
      (by rw [hgoScratch]; exact hgoCap)
      rfl hin hout hedges hgraphN
      hbuyerPrefixArray hbuyerLocalArray
      hgoodPrefixArray hgoodLocalArray
      hbkPrefix hboPrefix hbtPrefix
      hgkPrefix hgoPrefix
  have hrBody : Run B
      (s.uniformMarketVertexBody (n := n))
      ρ υ (s.writeAndCopyVertexCost G v) := by
    simpa [s.uniformMarketVertexBody_eq v]
      using hrVertex
  have hnextB : v.val + 1 < B := by omega
  have hidx : (Expr.var "market.v").evalB B υ =
      some v.val := by
    simpa only [hvυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.v")
        (by simpa only [hvυ] using
          (lt_of_lt_of_le v.isLt
            (by omega : n ≤ B))))
  have hone : (Expr.lit 1).evalB B υ = some 1 :=
    evalB_lit (by omega)
  have hinc : (Expr.add (.var "market.v")
      (.lit 1)).evalB B υ =
        some (v.val + 1) := by
    exact evalB_bin (op := .add) hidx hone hnextB
  let τ := υ.setVar "market.v" (v.val + 1)
  have hrInc : Run B
      (.assign "market.v"
        (.add (.var "market.v") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hinc)
  have hr : Run B (s.marketVertexBody (n := n))
      ρ τ K := by
    have h : Run B (s.marketVertexBody (n := n)) ρ τ
        (s.writeAndCopyVertexCost G v + 4) := hrBody.seq hrInc
    exact h.mono hK
  have hprefixτ : s.MarketFivePrefixes G τ := by
    have hvτ : τ.vars "market.v" = v.val + 1 := by
      simp [τ, Env.setVar]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [MarketFivePrefixes, hvτ]
        using (by
          rw [hrInc.frame_arr "market.short.buyerKind"
            (by decide)]
          exact hbkυ)
    · simpa [MarketFivePrefixes, hvτ]
        using (by
          rw [hrInc.frame_arr "market.short.buyerOwner"
            (by decide)]
          exact hboυ)
    · simpa [MarketFivePrefixes, hvτ]
        using (by
          rw [hrInc.frame_arr "market.short.buyerTarget"
            (by decide)]
          exact hbtυ)
    · simpa [MarketFivePrefixes, hvτ]
        using (by
          rw [hrInc.frame_arr "market.short.goodKind"
            (by decide)]
          exact hgkυ)
    · simpa [MarketFivePrefixes, hvτ]
        using (by
          rw [hrInc.frame_arr "market.short.goodOwner"
            (by decide)]
          exact hgoυ)
  have hmemυ : s.MarketPersistentMemory G υ := by
    refine ⟨hinυ, houtυ, hedgesυ, hgraphNυ,
      hbuyerPrefixυ, hbuyerLocalυ,
      hgoodPrefixυ, hgoodLocalυ, ?_, ?_, ?_⟩
    · rw [hrVertex.frame_var "market.count" (by
        change "market.count" ∉ claimThreeReleaseScale.writeAndCopyVertex.wvars
        decide)]
      exact hcount
    · rw [hrVertex.frame_var "market.size" (by
        change "market.size" ∉ claimThreeReleaseScale.writeAndCopyVertex.wvars
        decide)]
      exact hsize
    · exact s.MarketScratchCapacities_of_run G
        hrVertex ⟨hbkScratch, hboScratch,
          hbtScratch, hgkScratch, hgoScratch⟩
  have hmemτ : s.MarketPersistentMemory G τ := by
    simpa [MarketPersistentMemory,
      MarketScratchCapacities, τ, Env.setVar]
      using hmemυ
  refine ⟨τ, hr, ?_, ?_⟩
  · exact ⟨hprefixτ, by simp [τ, Env.setVar] <;> omega,
      hmemτ⟩
  · simp [τ, Env.setVar, v]

end ThresholdMarketScale
end FairDivision.FE.Hardness
