import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketLoadAndCopySegmentRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketAllFieldPrefixes
import Mathlib.Tactic

/-!
# Copy all three local buyer fields into global descriptor arrays

The buyer role code, owner, and target have the same computed block
start and length. Three uses of the generic load-and-copy program fill
their global prefixes in sequence without changing the local scratch
sources.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketSegmentCopyStepRAM
open MarketLoadAndCopySegmentRAM MarketBlockPrefixWords

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def copyLocalBuyerFields : Com :=
  .seq (loadAndCopySegment
      "market.buyerPrefix" "market.buyerLocal"
      "descriptor.buyerKind" "market.short.buyerKind")
    (.seq (loadAndCopySegment
      "market.buyerPrefix" "market.buyerLocal"
      "descriptor.buyerOwner" "market.short.buyerOwner")
      (loadAndCopySegment
        "market.buyerPrefix" "market.buyerLocal"
        "descriptor.buyerTarget" "market.short.buyerTarget"))

def buyerCopyCost : ℕ :=
  14 * (s.buyerBlockKindWords G v).length + 12 +
  (14 * (s.buyerBlockOwnerWords G v).length + 12) +
  (14 * (s.buyerBlockTargetWords G v).length + 12)

theorem copyLocalBuyerFields_run
    (B : ℕ)
    (hN : n + 1 < B)
    (hTotal : prefixSum
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      n < B)
    (hKindTargetB :
      (s.buyerKindBlocksWords G).length < B)
    (hOwnerTargetB :
      (s.buyerOwnerBlocksWords G).length < B)
    (hTargetTargetB :
      (s.buyerTargetBlocksWords G).length < B)
    (hkindWords :
      ∀ w ∈ s.buyerBlockKindWords G v, w < B)
    (hownerWords :
      ∀ w ∈ s.buyerBlockOwnerWords G v, w < B)
    (htargetWords :
      ∀ w ∈ s.buyerBlockTargetWords G v, w < B)
    (hkindCount :
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
        (s.buyerBlockKindWords G v).length)
    (hownerCount :
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
        (s.buyerBlockOwnerWords G v).length)
    (htargetCount :
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by simpa [s.buyerLocalWords_length]
          using v.isLt) =
        (s.buyerBlockTargetWords G v).length)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hprefixArray : σ.arrs "market.buyerPrefix" =
      prefixWords (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)))
    (hlocalArray : σ.arrs "market.buyerLocal" =
      s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
    (hkindSource : SourcePrefix
      "descriptor.buyerKind"
      (s.buyerBlockKindWords G v) σ)
    (hownerSource : SourcePrefix
      "descriptor.buyerOwner"
      (s.buyerBlockOwnerWords G v) σ)
    (htargetSource : SourcePrefix
      "descriptor.buyerTarget"
      (s.buyerBlockTargetWords G v) σ)
    (hkindPrefix : PrefixFilled
      (s.buyerKindBlocksWords G)
      (σ.arrs "market.short.buyerKind")
      (prefixSum
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
        v.val))
    (hownerPrefix : PrefixFilled
      (s.buyerOwnerBlocksWords G)
      (σ.arrs "market.short.buyerOwner")
      (prefixSum
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
        v.val))
    (htargetPrefix : PrefixFilled
      (s.buyerTargetBlocksWords G)
      (σ.arrs "market.short.buyerTarget")
      (prefixSum
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
        v.val)) :
    ∃ τ, Run B (copyLocalBuyerFields)
      σ τ (s.buyerCopyCost G v) ∧
      PrefixFilled (s.buyerKindBlocksWords G)
        (τ.arrs "market.short.buyerKind")
        (prefixSum
          (s.buyerLocalWords (n := n)
            (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.buyerOwnerBlocksWords G)
        (τ.arrs "market.short.buyerOwner")
        (prefixSum
          (s.buyerLocalWords (n := n)
            (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.buyerTargetBlocksWords G)
        (τ.arrs "market.short.buyerTarget")
        (prefixSum
          (s.buyerLocalWords (n := n)
            (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      τ.vars "market.v" = v.val ∧
      τ.arrs "market.buyerPrefix" =
        prefixWords (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G)) ∧
      τ.arrs "market.buyerLocal" =
        s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let localPop := s.buyerLocalWords (n := n)
    (graphInDegreeWords G) (graphOutDegreeWords G)
  have hlen : localPop.length = n := by
    simp [localPop, s.buyerLocalWords_length]
  let vi : Fin localPop.length :=
    ⟨v.val, by simpa [hlen] using v.isLt⟩
  have hkindSeg : TargetSegment
      (s.buyerKindBlocksWords G)
      (s.buyerBlockKindWords G v)
      (prefixSum localPop v.val) := by
    simpa [localPop,
      s.buyerGlobalPrefix_eq_numeric G v]
      using s.buyerKindGlobal_segment G v
  have hownerSeg : TargetSegment
      (s.buyerOwnerBlocksWords G)
      (s.buyerBlockOwnerWords G v)
      (prefixSum localPop v.val) := by
    simpa [localPop,
      s.buyerOwnerGlobalPrefix_eq_numeric G v]
      using s.buyerOwnerGlobal_segment G v
  have htargetSeg : TargetSegment
      (s.buyerTargetBlocksWords G)
      (s.buyerBlockTargetWords G v)
      (prefixSum localPop v.val) := by
    simpa [localPop,
      s.buyerTargetGlobalPrefix_eq_numeric G v]
      using s.buyerTargetGlobal_segment G v
  obtain ⟨σ₁, hrKind, hkind₁,
      _, hv₁, hprefix₁, hlocal₁,
      hin₁, hout₁⟩ :=
    loadAndCopySegment_run
      "market.buyerPrefix" "market.buyerLocal"
      "descriptor.buyerKind" "market.short.buyerKind"
      (by decide) (by decide) (by decide)
      localPop (s.buyerKindBlocksWords G)
      (s.buyerBlockKindWords G v)
      vi B (by simpa [hlen] using hN)
      (by simpa [hlen] using hTotal)
      hKindTargetB hkindWords
      (by simpa [vi, localPop] using hkindCount)
      hkindSeg σ hv
      (by simpa [localPop] using hprefixArray)
      (by simpa [localPop] using hlocalArray)
      hkindSource
      (by simpa [localPop] using hkindPrefix)
  have hownerSource₁ : SourcePrefix
      "descriptor.buyerOwner"
      (s.buyerBlockOwnerWords G v) σ₁ := by
    intro j hj
    rw [hrKind.frame_arr "descriptor.buyerOwner"
      (by decide)]
    exact hownerSource j hj
  have hownerPrefix₁ : PrefixFilled
      (s.buyerOwnerBlocksWords G)
      (σ₁.arrs "market.short.buyerOwner")
      (prefixSum localPop v.val) := by
    rw [hrKind.frame_arr "market.short.buyerOwner"
      (by decide)]
    exact hownerPrefix
  obtain ⟨σ₂, hrOwner, howner₂,
      _, hv₂, hprefix₂, hlocal₂,
      hin₂, hout₂⟩ :=
    loadAndCopySegment_run
      "market.buyerPrefix" "market.buyerLocal"
      "descriptor.buyerOwner" "market.short.buyerOwner"
      (by decide) (by decide) (by decide)
      localPop (s.buyerOwnerBlocksWords G)
      (s.buyerBlockOwnerWords G v)
      vi B (by simpa [hlen] using hN)
      (by simpa [hlen] using hTotal)
      hOwnerTargetB hownerWords
      (by simpa [vi, localPop] using hownerCount)
      hownerSeg σ₁ hv₁ hprefix₁ hlocal₁
      hownerSource₁ hownerPrefix₁
  have htargetSource₂ : SourcePrefix
      "descriptor.buyerTarget"
      (s.buyerBlockTargetWords G v) σ₂ := by
    intro j hj
    rw [hrOwner.frame_arr "descriptor.buyerTarget"
      (by decide)]
    rw [hrKind.frame_arr "descriptor.buyerTarget"
      (by decide)]
    exact htargetSource j hj
  have htargetPrefix₂ : PrefixFilled
      (s.buyerTargetBlocksWords G)
      (σ₂.arrs "market.short.buyerTarget")
      (prefixSum localPop v.val) := by
    rw [hrOwner.frame_arr "market.short.buyerTarget"
      (by decide)]
    rw [hrKind.frame_arr "market.short.buyerTarget"
      (by decide)]
    exact htargetPrefix
  obtain ⟨τ, hrTarget, htargetτ,
      _, hvτ, hprefixτ, hlocalτ,
      hinτ, houtτ⟩ :=
    loadAndCopySegment_run
      "market.buyerPrefix" "market.buyerLocal"
      "descriptor.buyerTarget" "market.short.buyerTarget"
      (by decide) (by decide) (by decide)
      localPop (s.buyerTargetBlocksWords G)
      (s.buyerBlockTargetWords G v)
      vi B (by simpa [hlen] using hN)
      (by simpa [hlen] using hTotal)
      hTargetTargetB htargetWords
      (by simpa [vi, localPop] using htargetCount)
      htargetSeg σ₂ hv₂ hprefix₂ hlocal₂
      htargetSource₂ htargetPrefix₂
  have hnextKind : prefixSum localPop (v.val + 1) =
      prefixSum localPop v.val +
        (s.buyerBlockKindWords G v).length := by
    rw [prefixSum_succ,
      List.getD_eq_getElem _ _ vi.isLt]
    exact congrArg (prefixSum localPop v.val + ·)
      (by simpa [vi] using hkindCount)
  have hnextOwner : prefixSum localPop (v.val + 1) =
      prefixSum localPop v.val +
        (s.buyerBlockOwnerWords G v).length := by
    rw [prefixSum_succ,
      List.getD_eq_getElem _ _ vi.isLt]
    exact congrArg (prefixSum localPop v.val + ·)
      (by simpa [vi] using hownerCount)
  have hnextTarget : prefixSum localPop (v.val + 1) =
      prefixSum localPop v.val +
        (s.buyerBlockTargetWords G v).length := by
    rw [prefixSum_succ,
      List.getD_eq_getElem _ _ vi.isLt]
    exact congrArg (prefixSum localPop v.val + ·)
      (by simpa [vi] using htargetCount)
  have hkindτ : PrefixFilled
      (s.buyerKindBlocksWords G)
      (τ.arrs "market.short.buyerKind")
      (prefixSum localPop (v.val + 1)) := by
    rw [hrTarget.frame_arr "market.short.buyerKind"
      (by decide)]
    rw [hrOwner.frame_arr "market.short.buyerKind"
      (by decide)]
    simpa [hnextKind] using hkind₁
  have hownerτ : PrefixFilled
      (s.buyerOwnerBlocksWords G)
      (τ.arrs "market.short.buyerOwner")
      (prefixSum localPop (v.val + 1)) := by
    rw [hrTarget.frame_arr "market.short.buyerOwner"
      (by decide)]
    simpa [hnextOwner] using howner₂
  refine ⟨τ, ?_, hkindτ, hownerτ,
    by
      change PrefixFilled (s.buyerTargetBlocksWords G) _ (prefixSum localPop (v.val + 1))
      rw [hnextTarget]
      exact htargetτ,
    hvτ, hprefixτ, hlocalτ, ?_, ?_⟩
  · simpa [copyLocalBuyerFields,
      buyerCopyCost, Nat.add_assoc]
      using hrKind.seq (hrOwner.seq hrTarget)
  · exact hinτ.trans (hin₂.trans hin₁)
  · exact houtτ.trans (hout₂.trans hout₁)

end ThresholdMarketScale
end FairDivision.FE.Hardness
