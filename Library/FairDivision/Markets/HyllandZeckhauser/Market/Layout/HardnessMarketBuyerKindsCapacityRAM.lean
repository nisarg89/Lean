import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerKindsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketScratchCapacity
import Mathlib.Tactic

/-!
# Buyer-kind writer on a uniform physical scratch array

The six-group writer was proved on an exact local array. This adapter
replays the same successful IMP+ trace on a fixed-capacity scratch
array and returns the exact local words as a logical prefix. It does
not allocate or resize RAM arrays.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM
open MarketScratchCapacity
open MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

theorem writeBuyerKinds_capacity
    (B h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card)
    (hN : (s.buyerBlockKindWords G v).length < B)
    (σ : Env)
    (hcapacity :
      (s.buyerBlockKindWords G v).length ≤
        (σ.arrs "descriptor.buyerKind").length)
    (hcursor : σ.vars "descriptor.i" = 0)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B) :
    ∃ τ, Run B (s.writeBuyerKinds) σ τ
      (s.buyerKindsCost G v) ∧
      SourcePrefix "descriptor.buyerKind"
        (s.buyerBlockKindWords G v) τ ∧
      τ.vars "descriptor.i" =
        (s.buyerBlockKindWords G v).length ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let target := s.buyerBlockKindWords G v
  let small := truncateScratch σ
    "descriptor.buyerKind" target.length
  have hlen :
      (small.arrs "descriptor.buyerKind").length =
        target.length :=
    truncateScratch_length σ
      "descriptor.buyerKind" target.length hcapacity
  obtain ⟨small', hrSmall, htarget,
      hi', hh', ho', hin', hout'⟩ :=
    s.writeBuyerKinds_run G v B h o
      hh ho hN small hlen
      (by simpa [small, truncateScratch] using hcursor)
      (by simpa [small, truncateScratch] using hdegreeIn)
      (by simpa [small, truncateScratch] using hdegreeOut)
      hh2 ho2 hUniform
  obtain ⟨τ, hrLarge, hExt⟩ :=
    FairDivision.FE.sparseRun_extend_arrays
      hrSmall (truncateScratch_extension σ
        "descriptor.buyerKind" target.length)
  obtain ⟨extra, harray⟩ :=
    hExt.2.2.2 "descriptor.buyerKind"
  have hsource : SourcePrefix
      "descriptor.buyerKind" target τ := by
    exact sourcePrefix_of_extended_result
      "descriptor.buyerKind" target extra τ
      (by simpa [target, htarget] using harray)
  refine ⟨τ, hrLarge, hsource,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hExt.1]
    exact hi'
  · rw [← hExt.1]
    exact hh'
  · rw [← hExt.1]
    exact ho'
  · rw [← hExt.2.1]
    simpa [small, truncateScratch]
      using hin'
  · rw [← hExt.2.2.1]
    simpa [small, truncateScratch]
      using hout'

end ThresholdMarketScale
end FairDivision.FE.Hardness
