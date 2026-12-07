import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSegmentSetupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSegmentCopyLoopRAM
import Mathlib.Tactic

/-!
# Load a market block boundary and copy its local field

This uniform two-phase RAM program reads the numeric prefix and local
population, then copies exactly that many words from a fixed-capacity
scratch array into a global descriptor field. The theorem is generic
over the five fields; their individual target segments are established
in `HardnessMarketGlobalFieldSegments`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLoadAndCopySegmentRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketBlockPrefixWords
open MarketTagArrayPrefix
open MarketSegmentCopyStepRAM
open MarketSegmentCopyLoopRAM
open MarketSegmentSetupRAM

def loadAndCopySegment
    (prefixName localName src dst : String) : Com :=
  .seq (loadSegment prefixName localName)
    (copySegment src dst)

theorem loadAndCopySegment_run
    (prefixName localName src dst : String)
    (hsrcDst : src ≠ dst)
    (hprefixDst : prefixName ≠ dst)
    (hlocalDst : localName ≠ dst)
    (localPop target block : List ℕ)
    (v : Fin localPop.length) (B : ℕ)
    (hN : localPop.length + 1 < B)
    (hTotal : prefixSum localPop localPop.length < B)
    (hTargetB : target.length < B)
    (hwords : ∀ w ∈ block, w < B)
    (hcount : localPop[v.val] = block.length)
    (hsegment : TargetSegment target block
      (prefixSum localPop v.val))
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hprefixArray : σ.arrs prefixName =
      prefixWords localPop)
    (hlocalArray : σ.arrs localName = localPop)
    (hsource : SourcePrefix src block σ)
    (hglobal : PrefixFilled target (σ.arrs dst)
      (prefixSum localPop v.val)) :
    ∃ τ, Run B
      (loadAndCopySegment prefixName localName src dst)
      σ τ (14 * block.length + 12) ∧
      PrefixFilled target (τ.arrs dst)
        (prefixSum localPop v.val + block.length) ∧
      SourcePrefix src block τ ∧
      τ.vars "market.v" = v.val ∧
      τ.arrs prefixName = prefixWords localPop ∧
      τ.arrs localName = localPop ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrLoad, hbase, hcountυ,
      hvυ, hprefixυ, hlocalυ, hinυ, houtυ⟩ :=
    loadSegment_run prefixName localName
      localPop v B hN hTotal σ
      hv hprefixArray hlocalArray
  have hsourceυ : SourcePrefix src block υ := by
    intro j hj
    rw [hrLoad.frame_arr src (by
      change src ∉ ([] : List String)
      simp)]
    exact hsource j hj
  have hglobalυ : PrefixFilled target (υ.arrs dst)
      (prefixSum localPop v.val) := by
    rw [hrLoad.frame_arr dst (by
      change dst ∉ ([] : List String)
      simp)]
    exact hglobal
  obtain ⟨τ, hrCopy, hpτ, hsτ, _, hbτ,
      hcτ, hinτ, houtτ⟩ :=
    (copySegment_spec src dst hsrcDst
      target block (prefixSum localPop v.val)
      B hsegment hTargetB hwords) υ
      ⟨hglobalυ, hsourceυ, hbase,
        by simpa [hcount] using hcountυ⟩
  have hvτ : τ.vars "market.v" = v.val := by
    rw [hrCopy.frame_var "market.v" (by
      change "market.v" ∉ (["segment.i", "segment.i"] : List String)
      decide)]
    exact hvυ
  have hprefixτ : τ.arrs prefixName =
      prefixWords localPop := by
    rw [hrCopy.frame_arr prefixName (by
      change prefixName ∉ [dst]
      simpa only [List.mem_singleton] using hprefixDst)]
    exact hprefixυ
  have hlocalτ : τ.arrs localName = localPop := by
    rw [hrCopy.frame_arr localName (by
      change localName ∉ [dst]
      simpa only [List.mem_singleton] using hlocalDst)]
    exact hlocalυ
  refine ⟨τ, ?_, hpτ, hsτ, hvτ,
    hprefixτ, hlocalτ, ?_, ?_⟩
  · have hCost : 6 + (14 * block.length + 6) = 14 * block.length + 12 := by omega
    simpa only [loadAndCopySegment, hCost] using hrLoad.seq hrCopy
  · exact hinτ.trans hinυ
  · exact houtτ.trans houtυ

end MarketLoadAndCopySegmentRAM
end FairDivision.FE.Hardness
