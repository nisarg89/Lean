import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketLoadAndCopySegmentRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketAllFieldPrefixes
import Mathlib.Tactic

/-!
# Copy both local listed-good fields into global descriptor arrays

The owner sentinel for balancing goods is written later as a constant
tail. Here each source vertex fills only its listed-good kind and owner
segments.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketSegmentCopyStepRAM
open MarketLoadAndCopySegmentRAM MarketBlockPrefixWords

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def copyLocalGoodFields : Com :=
  .seq (loadAndCopySegment
      "market.goodPrefix" "market.goodLocal"
      "descriptor.goodKind" "market.short.goodKind")
    (loadAndCopySegment
      "market.goodPrefix" "market.goodLocal"
      "descriptor.goodOwner" "market.short.goodOwner")

def goodCopyCost : ℕ :=
  14 * (s.goodBlockKindWords G v).length + 12 +
  (14 * (s.goodBlockOwnerWords G v).length + 12)

theorem copyLocalGoodFields_run
    (B : ℕ)
    (hN : n + 1 < B)
    (hTotal : prefixSum
      (s.goodLocalWords (n := n) (graphOutDegreeWords G)) n < B)
    (hKindTargetB :
      (s.goodKindBlocksWords G).length < B)
    (hOwnerTargetB :
      (s.goodOwnerBlocksWords G).length < B)
    (hkindWords :
      ∀ w ∈ s.goodBlockKindWords G v, w < B)
    (hownerWords :
      ∀ w ∈ s.goodBlockOwnerWords G v, w < B)
    (hkindCount :
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))[v.val]'(by simpa [s.goodLocalWords_length]
          using v.isLt) =
        (s.goodBlockKindWords G v).length)
    (hownerCount :
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))[v.val]'(by simpa [s.goodLocalWords_length]
          using v.isLt) =
        (s.goodBlockOwnerWords G v).length)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hprefixArray : σ.arrs "market.goodPrefix" =
      prefixWords (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)))
    (hlocalArray : σ.arrs "market.goodLocal" =
      s.goodLocalWords (n := n) (graphOutDegreeWords G))
    (hkindSource : SourcePrefix
      "descriptor.goodKind"
      (s.goodBlockKindWords G v) σ)
    (hownerSource : SourcePrefix
      "descriptor.goodOwner"
      (s.goodBlockOwnerWords G v) σ)
    (hkindPrefix : PrefixFilled
      (s.goodKindBlocksWords G)
      (σ.arrs "market.short.goodKind")
      (prefixSum
        (s.goodLocalWords (n := n) (graphOutDegreeWords G))
        v.val))
    (hownerPrefix : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (σ.arrs "market.short.goodOwner")
      (prefixSum
        (s.goodLocalWords (n := n) (graphOutDegreeWords G))
        v.val)) :
    ∃ τ, Run B (copyLocalGoodFields)
      σ τ (s.goodCopyCost G v) ∧
      PrefixFilled (s.goodKindBlocksWords G)
        (τ.arrs "market.short.goodKind")
        (prefixSum
          (s.goodLocalWords (n := n) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.goodOwnerBlocksWords G)
        (τ.arrs "market.short.goodOwner")
        (prefixSum
          (s.goodLocalWords (n := n) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      τ.vars "market.v" = v.val ∧
      τ.arrs "market.goodPrefix" =
        prefixWords (s.goodLocalWords (n := n)
          (graphOutDegreeWords G)) ∧
      τ.arrs "market.goodLocal" =
        s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let localPop := s.goodLocalWords (n := n)
    (graphOutDegreeWords G)
  have hlen : localPop.length = n := by
    simp [localPop, s.goodLocalWords_length]
  let vi : Fin localPop.length :=
    ⟨v.val, by simpa [hlen] using v.isLt⟩
  have hkindSeg : TargetSegment
      (s.goodKindBlocksWords G)
      (s.goodBlockKindWords G v)
      (prefixSum localPop v.val) := by
    simpa [localPop,
      s.goodGlobalPrefix_eq_numeric G v]
      using s.goodKindGlobal_segment G v
  have hownerSeg : TargetSegment
      (s.goodOwnerBlocksWords G)
      (s.goodBlockOwnerWords G v)
      (prefixSum localPop v.val) := by
    simpa [localPop,
      s.goodOwnerGlobalPrefix_eq_numeric G v]
      using s.goodOwnerGlobal_segment G v
  obtain ⟨σ₁, hrKind, hkind₁,
      _, hv₁, hprefix₁, hlocal₁,
      hin₁, hout₁⟩ :=
    loadAndCopySegment_run
      "market.goodPrefix" "market.goodLocal"
      "descriptor.goodKind" "market.short.goodKind"
      (by decide) (by decide) (by decide)
      localPop (s.goodKindBlocksWords G)
      (s.goodBlockKindWords G v)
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
      "descriptor.goodOwner"
      (s.goodBlockOwnerWords G v) σ₁ := by
    intro j hj
    rw [hrKind.frame_arr "descriptor.goodOwner"
      (by decide)]
    exact hownerSource j hj
  have hownerPrefix₁ : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (σ₁.arrs "market.short.goodOwner")
      (prefixSum localPop v.val) := by
    rw [hrKind.frame_arr "market.short.goodOwner"
      (by decide)]
    exact hownerPrefix
  obtain ⟨τ, hrOwner, hownerτ,
      _, hvτ, hprefixτ, hlocalτ,
      hinτ, houtτ⟩ :=
    loadAndCopySegment_run
      "market.goodPrefix" "market.goodLocal"
      "descriptor.goodOwner" "market.short.goodOwner"
      (by decide) (by decide) (by decide)
      localPop (s.goodOwnerBlocksWords G)
      (s.goodBlockOwnerWords G v)
      vi B (by simpa [hlen] using hN)
      (by simpa [hlen] using hTotal)
      hOwnerTargetB hownerWords
      (by simpa [vi, localPop] using hownerCount)
      hownerSeg σ₁ hv₁ hprefix₁ hlocal₁
      hownerSource₁ hownerPrefix₁
  have hnextKind : prefixSum localPop (v.val + 1) =
      prefixSum localPop v.val +
        (s.goodBlockKindWords G v).length := by
    rw [prefixSum_succ,
      List.getD_eq_getElem _ _ vi.isLt]
    exact congrArg (prefixSum localPop v.val + ·)
      (by simpa [vi] using hkindCount)
  have hnextOwner : prefixSum localPop (v.val + 1) =
      prefixSum localPop v.val +
        (s.goodBlockOwnerWords G v).length := by
    rw [prefixSum_succ,
      List.getD_eq_getElem _ _ vi.isLt]
    exact congrArg (prefixSum localPop v.val + ·)
      (by simpa [vi] using hownerCount)
  have hkindτ : PrefixFilled
      (s.goodKindBlocksWords G)
      (τ.arrs "market.short.goodKind")
      (prefixSum localPop (v.val + 1)) := by
    rw [hrOwner.frame_arr "market.short.goodKind"
      (by decide)]
    simpa [hnextKind] using hkind₁
  refine ⟨τ, ?_, hkindτ,
    by
      change PrefixFilled (s.goodOwnerBlocksWords G) _ (prefixSum localPop (v.val + 1))
      rw [hnextOwner]
      exact hownerτ,
    hvτ, hprefixτ, hlocalτ, ?_, ?_⟩
  · simpa [copyLocalGoodFields,
      goodCopyCost, Nat.add_assoc]
      using hrKind.seq hrOwner
  · exact hinτ.trans hin₁
  · exact houtτ.trans hout₁

end ThresholdMarketScale
end FairDivision.FE.Hardness
