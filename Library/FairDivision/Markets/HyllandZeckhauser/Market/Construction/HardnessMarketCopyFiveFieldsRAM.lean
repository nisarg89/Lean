import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalBuyerFieldsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalGoodFieldsRAM
import Mathlib.Tactic

/-!
# Transfer all five local descriptor fields to global market arrays

The local producer leaves five scratch prefixes. The buyer and good
copy passes place those prefixes at their degree-computed global
offsets. This is the shared vertex-copy step for the market builder.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketSegmentCopyStepRAM
open MarketBlockPrefixWords

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def copyLocalFiveFields : Com :=
  .seq (copyLocalBuyerFields)
    (copyLocalGoodFields)

def fiveCopyCost : ℕ :=
  s.buyerCopyCost G v + s.goodCopyCost G v

theorem copyLocalFiveFields_run
    (B : ℕ)
    (hnB : n + 1 < B)
    (hbuyerTotal : prefixSum
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      n < B)
    (hgoodTotal : prefixSum
      (s.goodLocalWords (n := n) (graphOutDegreeWords G)) n < B)
    (hbkB : (s.buyerKindBlocksWords G).length < B)
    (hboB : (s.buyerOwnerBlocksWords G).length < B)
    (hbtB : (s.buyerTargetBlocksWords G).length < B)
    (hgkB : (s.goodKindBlocksWords G).length < B)
    (hgoB : (s.goodOwnerBlocksWords G).length < B)
    (hbkWords : ∀ w ∈ s.buyerBlockKindWords G v, w < B)
    (hboWords : ∀ w ∈ s.buyerBlockOwnerWords G v, w < B)
    (hbtWords : ∀ w ∈ s.buyerBlockTargetWords G v, w < B)
    (hgkWords : ∀ w ∈ s.goodBlockKindWords G v, w < B)
    (hgoWords : ∀ w ∈ s.goodBlockOwnerWords G v, w < B)
    (hbkCount : (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
        (s.buyerBlockKindWords G v).length)
    (hboCount : (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
        (s.buyerBlockOwnerWords G v).length)
    (hbtCount : (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
        (s.buyerBlockTargetWords G v).length)
    (hgkCount : (s.goodLocalWords (n := n)
      (graphOutDegreeWords G))[v.val]'(by simpa [s.goodLocalWords_length]
          using v.isLt) =
        (s.goodBlockKindWords G v).length)
    (hgoCount : (s.goodLocalWords (n := n)
      (graphOutDegreeWords G))[v.val]'(by simpa [s.goodLocalWords_length]
          using v.isLt) =
        (s.goodBlockOwnerWords G v).length)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hbuyerPrefixArray :
      σ.arrs "market.buyerPrefix" = prefixWords
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G)))
    (hbuyerLocalArray :
      σ.arrs "market.buyerLocal" =
        s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
    (hgoodPrefixArray :
      σ.arrs "market.goodPrefix" = prefixWords
        (s.goodLocalWords (n := n) (graphOutDegreeWords G)))
    (hgoodLocalArray :
      σ.arrs "market.goodLocal" =
        s.goodLocalWords (n := n) (graphOutDegreeWords G))
    (hbkSource : SourcePrefix "descriptor.buyerKind"
      (s.buyerBlockKindWords G v) σ)
    (hboSource : SourcePrefix "descriptor.buyerOwner"
      (s.buyerBlockOwnerWords G v) σ)
    (hbtSource : SourcePrefix "descriptor.buyerTarget"
      (s.buyerBlockTargetWords G v) σ)
    (hgkSource : SourcePrefix "descriptor.goodKind"
      (s.goodBlockKindWords G v) σ)
    (hgoSource : SourcePrefix "descriptor.goodOwner"
      (s.goodBlockOwnerWords G v) σ)
    (hbkPrefix : PrefixFilled
      (s.buyerKindBlocksWords G)
      (σ.arrs "market.short.buyerKind")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val))
    (hboPrefix : PrefixFilled
      (s.buyerOwnerBlocksWords G)
      (σ.arrs "market.short.buyerOwner")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val))
    (hbtPrefix : PrefixFilled
      (s.buyerTargetBlocksWords G)
      (σ.arrs "market.short.buyerTarget")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val))
    (hgkPrefix : PrefixFilled
      (s.goodKindBlocksWords G)
      (σ.arrs "market.short.goodKind")
      (prefixSum (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) v.val))
    (hgoPrefix : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (σ.arrs "market.short.goodOwner")
      (prefixSum (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) v.val)) :
    ∃ τ, Run B (copyLocalFiveFields)
      σ τ (s.fiveCopyCost G v) ∧
      PrefixFilled (s.buyerKindBlocksWords G)
        (τ.arrs "market.short.buyerKind")
        (prefixSum (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.buyerOwnerBlocksWords G)
        (τ.arrs "market.short.buyerOwner")
        (prefixSum (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.buyerTargetBlocksWords G)
        (τ.arrs "market.short.buyerTarget")
        (prefixSum (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.goodKindBlocksWords G)
        (τ.arrs "market.short.goodKind")
        (prefixSum (s.goodLocalWords (n := n)
          (graphOutDegreeWords G)) (v.val + 1)) ∧
      PrefixFilled (s.goodOwnerBlocksWords G)
        (τ.arrs "market.short.goodOwner")
        (prefixSum (s.goodLocalWords (n := n)
          (graphOutDegreeWords G)) (v.val + 1)) ∧
      τ.vars "market.v" = v.val ∧
      τ.arrs "market.buyerPrefix" = prefixWords
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G)) ∧
      τ.arrs "market.buyerLocal" =
        s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G) ∧
      τ.arrs "market.goodPrefix" = prefixWords
        (s.goodLocalWords (n := n) (graphOutDegreeWords G)) ∧
      τ.arrs "market.goodLocal" =
        s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrBuyer, hbkυ, hboυ, hbtυ,
      hvυ, hbuyerPrefixυ, hbuyerLocalυ,
      hinυ, houtυ⟩ :=
    s.copyLocalBuyerFields_run G v B
      hnB hbuyerTotal hbkB hboB hbtB
      hbkWords hboWords hbtWords
      hbkCount hboCount hbtCount
      σ hv hbuyerPrefixArray hbuyerLocalArray
      hbkSource hboSource hbtSource
      hbkPrefix hboPrefix hbtPrefix
  have hgoodPrefixυ : υ.arrs "market.goodPrefix" =
      prefixWords (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) := by
    rw [hrBuyer.frame_arr "market.goodPrefix" (by decide)]
    exact hgoodPrefixArray
  have hgoodLocalυ : υ.arrs "market.goodLocal" =
      s.goodLocalWords (n := n) (graphOutDegreeWords G) := by
    rw [hrBuyer.frame_arr "market.goodLocal" (by decide)]
    exact hgoodLocalArray
  have hgkSourceυ : SourcePrefix "descriptor.goodKind"
      (s.goodBlockKindWords G v) υ := by
    intro j hj
    rw [hrBuyer.frame_arr "descriptor.goodKind" (by decide)]
    exact hgkSource j hj
  have hgoSourceυ : SourcePrefix "descriptor.goodOwner"
      (s.goodBlockOwnerWords G v) υ := by
    intro j hj
    rw [hrBuyer.frame_arr "descriptor.goodOwner" (by decide)]
    exact hgoSource j hj
  have hgkPrefixυ : PrefixFilled
      (s.goodKindBlocksWords G)
      (υ.arrs "market.short.goodKind")
      (prefixSum (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) v.val) := by
    rw [hrBuyer.frame_arr "market.short.goodKind" (by decide)]
    exact hgkPrefix
  have hgoPrefixυ : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (υ.arrs "market.short.goodOwner")
      (prefixSum (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) v.val) := by
    rw [hrBuyer.frame_arr "market.short.goodOwner" (by decide)]
    exact hgoPrefix
  obtain ⟨τ, hrGood, hgkτ, hgoτ,
      hvτ, hgoodPrefixτ, hgoodLocalτ,
      hinτ, houtτ⟩ :=
    s.copyLocalGoodFields_run G v B
      hnB hgoodTotal hgkB hgoB
      hgkWords hgoWords hgkCount hgoCount
      υ hvυ hgoodPrefixυ hgoodLocalυ
      hgkSourceυ hgoSourceυ
      hgkPrefixυ hgoPrefixυ
  have hbkτ : PrefixFilled
      (s.buyerKindBlocksWords G)
      (τ.arrs "market.short.buyerKind")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
        (v.val + 1)) := by
    rw [hrGood.frame_arr "market.short.buyerKind" (by decide)]
    exact hbkυ
  have hboτ : PrefixFilled
      (s.buyerOwnerBlocksWords G)
      (τ.arrs "market.short.buyerOwner")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
        (v.val + 1)) := by
    rw [hrGood.frame_arr "market.short.buyerOwner" (by decide)]
    exact hboυ
  have hbtτ : PrefixFilled
      (s.buyerTargetBlocksWords G)
      (τ.arrs "market.short.buyerTarget")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
        (v.val + 1)) := by
    rw [hrGood.frame_arr "market.short.buyerTarget" (by decide)]
    exact hbtυ
  have hbuyerPrefixτ : τ.arrs "market.buyerPrefix" =
      prefixWords (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) := by
    rw [hrGood.frame_arr "market.buyerPrefix" (by decide)]
    exact hbuyerPrefixυ
  have hbuyerLocalτ : τ.arrs "market.buyerLocal" =
      s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G) := by
    rw [hrGood.frame_arr "market.buyerLocal" (by decide)]
    exact hbuyerLocalυ
  refine ⟨τ, ?_, hbkτ, hboτ, hbtτ,
    hgkτ, hgoτ, hvτ,
    hbuyerPrefixτ, hbuyerLocalτ,
    hgoodPrefixτ, hgoodLocalτ, ?_, ?_⟩
  · simpa [copyLocalFiveFields, fiveCopyCost]
      using hrBuyer.seq hrGood
  · exact hinτ.trans hinυ
  · exact houtτ.trans houtυ

end ThresholdMarketScale
end FairDivision.FE.Hardness
