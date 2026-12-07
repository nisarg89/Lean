import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalVertexStepRAM
import Mathlib.Tactic

/-!
# Counted construction of the five global market fields

The source vertices are visited in increasing order. The three buyer
fields are complete when the vertex scan ends. The two good fields
have completed listed-good prefixes; a separate suffix pass adds the
balancing goods.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketBlockPrefixWords MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def buildFiveMarketFields : Com :=
  .seq (.assign "market.v" (.lit 0))
    (.while (.lt (.var "market.v")
      (.var "market.count"))
      (s.marketVertexBody (n := n)))

set_option maxHeartbeats 900000 in
include hG in
theorem buildFiveMarketFields_spec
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
      (fun σ =>
        s.MarketPersistentMemory G σ ∧
        (σ.arrs "market.short.buyerKind").length =
          (s.buyerKindBlocksWords G).length ∧
        (σ.arrs "market.short.buyerOwner").length =
          (s.buyerOwnerBlocksWords G).length ∧
        (σ.arrs "market.short.buyerTarget").length =
          (s.buyerTargetBlocksWords G).length ∧
        (σ.arrs "market.short.goodKind").length =
          (s.goodKindBlocksWords G).length ∧
        (σ.arrs "market.short.goodOwner").length =
          (s.goodOwnerBlocksWords G).length)
      (s.buildFiveMarketFields (n := n))
      (fun _ τ =>
        τ.arrs "market.short.buyerKind" =
          s.buyerKindBlocksWords G ∧
        τ.arrs "market.short.buyerOwner" =
          s.buyerOwnerBlocksWords G ∧
        τ.arrs "market.short.buyerTarget" =
          s.buyerTargetBlocksWords G ∧
        PrefixFilled (s.goodKindBlocksWords G)
          (τ.arrs "market.short.goodKind")
          (s.totalListedGoods G) ∧
        PrefixFilled (s.goodOwnerBlocksWords G)
          (τ.arrs "market.short.goodOwner")
          (s.totalListedGoods G) ∧
        τ.vars "market.v" = n ∧
        s.MarketPersistentMemory G τ)
      ((K + 4) * n + 6) := by
  let I := s.MarketFiveLoopInvariant G
  have hle : ∀ ρ, I ρ → ρ.vars "market.v" ≤ n :=
    fun _ hI => hI.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "market.count" = n := by
    intro ρ hI
    rcases hI with ⟨_, _, hmem⟩
    rcases hmem with
      ⟨_, _, _, _, _, _, _, _, hcount, _, _⟩
    exact hcount
  have hstep := s.marketVertexBody_spec G hG B K
    hnB hB3 hNB hUniform hmarketB hscale
    hbkGlobalB hboGlobalB hbtGlobalB
    hgkGlobalB hgoGlobalB hvertex
  have hloop := Spec.forRangeZero
    "market.v" "market.count" I n K
    (by omega) hle hcount hstep
  intro σ ⟨hmem, hbkLength, hboLength,
      hbtLength, hgkLength, hgoLength⟩
  have hmemZero : s.MarketPersistentMemory G
      (σ.setVar "market.v" 0) := by
    simpa [MarketPersistentMemory,
      MarketScratchCapacities, Env.setVar]
      using hmem
  have hprefixZero : s.MarketFivePrefixes G
      (σ.setVar "market.v" 0) :=
    s.MarketFivePrefixes_zero G σ
      hbkLength hboLength hbtLength
      hgkLength hgoLength
  have hpre : I (σ.setVar "market.v" 0) :=
    ⟨hprefixZero, by simp [Env.setVar], hmemZero⟩
  obtain ⟨τ, hr, hIτ, hvτ⟩ := hloop σ hpre
  rcases hIτ with ⟨hprefixτ, _, hmemτ⟩
  rcases hprefixτ with
    ⟨hbkPrefix, hboPrefix, hbtPrefix,
      hgkPrefix, hgoPrefix⟩
  rcases s.globalBlockFields_lengths G hG with
    ⟨hbkLengthTarget, hboLengthTarget,
      hbtLengthTarget, _, _⟩
  have hbuyerSum : prefixSum
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      n = s.marketSize G :=
    s.buyerLocalWords_total G
  have hgoodSum : prefixSum
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))
      n = s.totalListedGoods G :=
    s.goodLocalWords_total G
  have hbkFull : τ.arrs "market.short.buyerKind" =
      s.buyerKindBlocksWords G := by
    apply PrefixFilled.finish
    simpa [hvτ, hbuyerSum, hbkLengthTarget]
      using hbkPrefix
  have hboFull : τ.arrs "market.short.buyerOwner" =
      s.buyerOwnerBlocksWords G := by
    apply PrefixFilled.finish
    simpa [hvτ, hbuyerSum, hboLengthTarget]
      using hboPrefix
  have hbtFull : τ.arrs "market.short.buyerTarget" =
      s.buyerTargetBlocksWords G := by
    apply PrefixFilled.finish
    simpa [hvτ, hbuyerSum, hbtLengthTarget]
      using hbtPrefix
  have hgkListed : PrefixFilled
      (s.goodKindBlocksWords G)
      (τ.arrs "market.short.goodKind")
      (s.totalListedGoods G) := by
    simpa [hvτ, hgoodSum] using hgkPrefix
  have hgoListed : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (τ.arrs "market.short.goodOwner")
      (s.totalListedGoods G) := by
    simpa [hvτ, hgoodSum] using hgoPrefix
  exact ⟨τ,
    by simpa [buildFiveMarketFields] using hr,
    hbkFull, hboFull, hbtFull,
    hgkListed, hgoListed, hvτ, hmemτ⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
