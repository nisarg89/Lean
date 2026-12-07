import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBalancingTailSetupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketConstantBlockRAM
import Mathlib.Tactic

/-!
# Complete the two global listed-good descriptor fields

The vertex loop fills listed-good prefixes. These two fixed programs
write the balancing-good suffix: role code five and absent owner `n`.
They reuse the same counted constant writer as the local role groups.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketBlockPrefixWords MarketTagArrayPrefix
open MarketBalancingTailSetupRAM MarketConstantBlockRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def writeBalancingKindTail : Com :=
  .seq prepareKindTail
    (fillConstantBlock "market.short.goodKind")

def writeBalancingOwnerTail : Com :=
  .seq prepareOwnerTail
    (fillConstantBlock "market.short.goodOwner")

include hG in
theorem writeBalancingKindTail_run
    (B : ℕ)
    (hnB : n < B)
    (hsizeB : s.marketSize G < B)
    (hfiveB : 5 < B)
    (σ : Env)
    (hcount : σ.vars "market.count" = n)
    (hprefix : σ.arrs "market.goodPrefix" =
      prefixWords (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)))
    (hsize : σ.vars "market.size" = s.marketSize G)
    (hgoodKind : PrefixFilled
      (s.goodKindBlocksWords G)
      (σ.arrs "market.short.goodKind")
      (s.totalListedGoods G)) :
    ∃ τ, Run B (writeBalancingKindTail)
      σ τ (11 * s.balancingGoodsCount G + 11) ∧
      τ.arrs "market.short.goodKind" =
        s.goodKindBlocksWords G ∧
      τ.vars "market.count" = n ∧
      τ.arrs "market.goodPrefix" =
        prefixWords (s.goodLocalWords (n := n)
          (graphOutDegreeWords G)) ∧
      τ.vars "market.size" = s.marketSize G ∧
      τ.vars "descriptor.end" = s.marketSize G ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let localCounts := s.goodLocalWords (n := n) (graphOutDegreeWords G)
  have hlen : localCounts.length = n := by
    simp [localCounts, s.goodLocalWords_length]
  have hstart : prefixSum localCounts localCounts.length =
      s.totalListedGoods G := by
    simpa [localCounts, hlen] using s.goodLocalWords_total G
  have hSplit : s.totalListedGoods G + s.balancingGoodsCount G = s.marketSize G := by
    simpa only [marketSize] using s.listedGoods_add_balancing_eq_buyers G hG
  have hstartB : prefixSum localCounts localCounts.length < B := by
    rw [hstart]
    omega
  have hstartLe : s.totalListedGoods G ≤
      s.marketSize G := by
    omega
  have hkindLength :
      (s.goodKindBlocksWords G).length =
        s.marketSize G :=
    s.goodKindBlocksWords_length G hG
  obtain ⟨υ, hrSetup, hi, he, hv,
      hc, hp, hm, hin, hout⟩ :=
    prepareKindTail_run localCounts B
      (s.marketSize G)
      (by simpa [hlen] using hnB)
      hstartB hsizeB hfiveB σ
      (by simpa [hlen] using hcount)
      (by simpa [localCounts] using hprefix) hsize
  have hgoodKindυ : PrefixFilled
      (s.goodKindBlocksWords G)
      (υ.arrs "market.short.goodKind")
      (s.totalListedGoods G) := by
    rw [hrSetup.frame_arr "market.short.goodKind"
      (by simp [prepareKindTail, Com.warrs])]
    exact hgoodKind
  have hblock : ∀ i (hsi : s.totalListedGoods G ≤ i)
      (hif : i < s.marketSize G),
      (s.goodKindBlocksWords G)[i]'(by omega) = 5 := by
    intro i hsi hif
    simpa [hkindLength] using
      s.goodKindBalancingTail_at G hG i hsi hif
  obtain ⟨τ, hrFill, hfilled, _, hend,
      _, hinFill, houtFill⟩ :=
    (fillConstantBlock_spec
      "market.short.goodKind"
      (s.goodKindBlocksWords G)
      (s.totalListedGoods G)
      (s.marketSize G) 5 B
      (by simpa [hkindLength] using hsizeB)
      hstartLe (by simp [hkindLength]) hfiveB
      hblock) υ
      ⟨hgoodKindυ, by simpa [hstart] using hi,
        he, hv⟩
  have hfull : τ.arrs "market.short.goodKind" =
      s.goodKindBlocksWords G := by
    apply PrefixFilled.finish
    simpa [hkindLength] using hfilled
  have hcountτ : τ.vars "market.count" = n := by
    rw [hrFill.frame_var "market.count" (by decide)]
    simpa [hlen] using hc
  have hprefixτ : τ.arrs "market.goodPrefix" =
      prefixWords (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) := by
    rw [hrFill.frame_arr "market.goodPrefix" (by decide)]
    simpa [localCounts] using hp
  have hsizeτ : τ.vars "market.size" =
      s.marketSize G := by
    rw [hrFill.frame_var "market.size" (by decide)]
    exact hm
  refine ⟨τ, ?_, hfull, hcountτ,
    hprefixτ, hsizeτ, hend, ?_, ?_⟩
  · have h := hrSetup.seq hrFill
    have hbal : s.marketSize G - s.totalListedGoods G =
        s.balancingGoodsCount G := by omega
    convert h using 1 <;> simp only [writeBalancingKindTail, hbal] <;> omega
  · exact hinFill.trans hin
  · exact houtFill.trans hout

include hG in
theorem writeBalancingOwnerTail_run
    (B : ℕ)
    (hnB : n < B)
    (hsizeB : s.marketSize G < B)
    (σ : Env)
    (hcount : σ.vars "market.count" = n)
    (hprefix : σ.arrs "market.goodPrefix" =
      prefixWords (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)))
    (hend : σ.vars "descriptor.end" =
      s.marketSize G)
    (hgoodOwner : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (σ.arrs "market.short.goodOwner")
      (s.totalListedGoods G)) :
    ∃ τ, Run B (writeBalancingOwnerTail)
      σ τ (11 * s.balancingGoodsCount G + 9) ∧
      τ.arrs "market.short.goodOwner" =
        s.goodOwnerBlocksWords G ∧
      τ.vars "market.count" = n ∧
      τ.arrs "market.goodPrefix" =
        prefixWords (s.goodLocalWords (n := n)
          (graphOutDegreeWords G)) ∧
      τ.vars "descriptor.end" = s.marketSize G ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let localCounts := s.goodLocalWords (n := n) (graphOutDegreeWords G)
  have hlen : localCounts.length = n := by
    simp [localCounts, s.goodLocalWords_length]
  have hstart : prefixSum localCounts localCounts.length =
      s.totalListedGoods G := by
    simpa [localCounts, hlen] using s.goodLocalWords_total G
  have hSplit : s.totalListedGoods G + s.balancingGoodsCount G = s.marketSize G := by
    simpa only [marketSize] using s.listedGoods_add_balancing_eq_buyers G hG
  have hstartB : prefixSum localCounts localCounts.length < B := by
    rw [hstart]
    omega
  have hstartLe : s.totalListedGoods G ≤
      s.marketSize G := by
    omega
  have hownerLength :
      (s.goodOwnerBlocksWords G).length =
        s.marketSize G :=
    s.goodOwnerBlocksWords_length G hG
  obtain ⟨υ, hrSetup, hi, hv,
      hc, hp, hin, hout⟩ :=
    prepareOwnerTail_run localCounts B
      (by simpa [hlen] using hnB)
      hstartB σ
      (by simpa [hlen] using hcount)
      (by simpa [localCounts] using hprefix)
  have hendυ : υ.vars "descriptor.end" =
      s.marketSize G := by
    rw [hrSetup.frame_var "descriptor.end"
      (by simp [prepareOwnerTail, Com.wvars])]
    exact hend
  have hgoodOwnerυ : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (υ.arrs "market.short.goodOwner")
      (s.totalListedGoods G) := by
    rw [hrSetup.frame_arr "market.short.goodOwner"
      (by simp [prepareOwnerTail, Com.warrs])]
    exact hgoodOwner
  have hblock : ∀ i (hsi : s.totalListedGoods G ≤ i)
      (hif : i < s.marketSize G),
      (s.goodOwnerBlocksWords G)[i]'(by omega) = n := by
    intro i hsi hif
    simpa [hownerLength] using
      s.goodOwnerBalancingTail_at G hG i hsi hif
  obtain ⟨τ, hrFill, hfilled, _, hendτ,
      _, hinFill, houtFill⟩ :=
    (fillConstantBlock_spec
      "market.short.goodOwner"
      (s.goodOwnerBlocksWords G)
      (s.totalListedGoods G)
      (s.marketSize G) n B
      (by simpa [hownerLength] using hsizeB)
      hstartLe (by simp [hownerLength]) hnB
      hblock) υ
      ⟨hgoodOwnerυ, by simpa [hstart] using hi,
        hendυ, by simpa only [hlen] using hv⟩
  have hfull : τ.arrs "market.short.goodOwner" =
      s.goodOwnerBlocksWords G := by
    apply PrefixFilled.finish
    simpa [hownerLength] using hfilled
  have hcountτ : τ.vars "market.count" = n := by
    rw [hrFill.frame_var "market.count" (by decide)]
    simpa [hlen] using hc
  have hprefixτ : τ.arrs "market.goodPrefix" =
      prefixWords (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) := by
    rw [hrFill.frame_arr "market.goodPrefix" (by decide)]
    simpa [localCounts] using hp
  refine ⟨τ, ?_, hfull, hcountτ,
    hprefixτ, hendτ, ?_, ?_⟩
  · have h := hrSetup.seq hrFill
    have hbal : s.marketSize G - s.totalListedGoods G =
        s.balancingGoodsCount G := by omega
    convert h using 1 <;> simp only [writeBalancingOwnerTail, hbal] <;> omega
  · exact hinFill.trans hin
  · exact houtFill.trans hout

end ThresholdMarketScale
end FairDivision.FE.Hardness
