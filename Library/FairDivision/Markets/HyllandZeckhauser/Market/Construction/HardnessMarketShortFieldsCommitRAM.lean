import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBalancingTailPairRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalFieldSemanticBridge
import Mathlib.Tactic

/-!
# Commit the completed market descriptor fields

The balancing suffix completes the block-word arrays. A single
copy-count assignment then invokes the existing charged five-array
commit, producing the short arrays consumed by the rectangular market
valuation writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def commitBuiltMarketFields : Com :=
  .seq (writeBothBalancingTails)
    (.seq (.assign "copy.count" (.var "market.size"))
      commitGlobalDescriptors)

theorem commitBuiltMarketFields_spec
    (B : ℕ)
    (hnB : n < B)
    (hsizeB : s.marketSize G < B)
    (hfiveB : 5 < B)
    (hbuyerKind : ∀ w ∈ s.buyerKindWords G, w < B)
    (hbuyerOwner : ∀ w ∈ s.buyerOwnerWords G, w < B)
    (hbuyerTarget : ∀ w ∈ s.buyerTargetWords G, w < B)
    (hgoodKind : ∀ w ∈ s.goodKindWords G hG, w < B)
    (hgoodOwner : ∀ w ∈ s.goodOwnerWords G hG, w < B) :
    Spec B
      (fun σ =>
        σ.arrs "market.short.buyerKind" =
          s.buyerKindBlocksWords G ∧
        σ.arrs "market.short.buyerOwner" =
          s.buyerOwnerBlocksWords G ∧
        σ.arrs "market.short.buyerTarget" =
          s.buyerTargetBlocksWords G ∧
        PrefixFilled (s.goodKindBlocksWords G)
          (σ.arrs "market.short.goodKind")
          (s.totalListedGoods G) ∧
        PrefixFilled (s.goodOwnerBlocksWords G)
          (σ.arrs "market.short.goodOwner")
          (s.totalListedGoods G) ∧
        s.MarketPersistentMemory G σ)
      (commitBuiltMarketFields)
      (fun _ τ =>
        s.ShortDescriptorArrays G hG τ ∧
        s.GlobalShortDescriptorArrays G hG τ)
      (22 * s.balancingGoodsCount G + 22 +
        5 * (12 * s.marketSize G + 6)) := by
  intro σ ⟨hbk, hbo, hbt, hgk, hgo, hmem⟩
  obtain ⟨υ, hrTails, hblocks,
      hcap, hsize, hinυ, houtυ⟩ :=
    s.writeBothBalancingTails_run G hG B
      hnB hsizeB hfiveB σ
      hbk hbo hbt hgk hgo hmem
  have hvalue : (Expr.var "market.size").evalB B υ =
      some (s.marketSize G) := by
    simpa only [hsize] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.size")
        (by simpa only [hsize] using hsizeB))
  let θ := υ.setVar "copy.count" (s.marketSize G)
  have hrCount : Run B
      (.assign "copy.count" (.var "market.size"))
      υ θ 2 := by
    simpa [θ, Expr.size] using (Run.assign hvalue)
  have hblocksθ : s.BlockShortDescriptorArrays G θ := by
    simpa [BlockShortDescriptorArrays, θ, Env.setVar]
      using hblocks
  have hcapθ : s.MarketScratchCapacities G θ := by
    simpa [MarketScratchCapacities, θ, Env.setVar]
      using hcap
  have hlengths : s.ShortDestinationLengths G θ := by
    simpa [ShortDestinationLengths,
      MarketScratchCapacities] using hcapθ
  have hpre : s.GlobalShortDescriptorArrays G hG θ ∧
      s.ShortDestinationLengths G θ ∧
      θ.vars "copy.count" = s.marketSize G :=
    s.blockShortDescriptorArrays_to_commitPre G hG θ
      hblocksθ hlengths
      (by simp [θ, Env.setVar])
  obtain ⟨τ, hrCommit, hshort, hglobal,
      _, _, _⟩ :=
    (s.commitGlobalDescriptors_spec G hG B
      hsizeB hbuyerKind hbuyerOwner
      hbuyerTarget hgoodKind hgoodOwner) θ hpre
  refine ⟨τ, ?_, hshort, hglobal⟩
  · unfold commitBuiltMarketFields
    convert hrTails.seq (hrCount.seq hrCommit) using 1 <;> omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
