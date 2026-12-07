import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerOwnersRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketScratchCapacity
import Mathlib.Tactic

/-!
# Buyer-owner writer on a uniform physical scratch array

The constant owner fill writes only the logical local buyer extent.
This capacity lift keeps one physical array across every graph vertex
and exposes the written owner block as a source prefix for the global
segment copy.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM MarketScratchCapacity

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

theorem writeBuyerOwners_capacity
    (B : ℕ) (hnB : n < B)
    (hN : (s.buyerBlockOwnerWords G v).length < B)
    (σ : Env)
    (hcapacity :
      (s.buyerBlockOwnerWords G v).length ≤
        (σ.arrs "descriptor.buyerOwner").length)
    (hcount : σ.vars "market.bcount" =
      s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card)
    (hvertex : σ.vars "market.v" = v.val) :
    ∃ τ, Run B (writeBuyerOwners) σ τ
      (11 * s.listedBuyersAt
        (G.inNeighbors v).card
        (G.outNeighbors v).card + 10) ∧
      SourcePrefix "descriptor.buyerOwner"
        (s.buyerBlockOwnerWords G v) τ ∧
      τ.vars "descriptor.i" =
        s.listedBuyersAt (G.inNeighbors v).card
          (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let target := s.buyerBlockOwnerWords G v
  let small := truncateScratch σ
    "descriptor.buyerOwner" target.length
  have hlen :
      (small.arrs "descriptor.buyerOwner").length =
        target.length :=
    truncateScratch_length σ
      "descriptor.buyerOwner" target.length hcapacity
  obtain ⟨small', hrSmall, htarget,
      hi', hin', hout'⟩ :=
    s.writeBuyerOwners_run G v B hnB hN
      small
      (by simpa [small, truncateScratch] using hcount)
      (by simpa [small, truncateScratch] using hvertex)
      hlen
  obtain ⟨τ, hrLarge, hExt⟩ :=
    FairDivision.FE.sparseRun_extend_arrays
      hrSmall (truncateScratch_extension σ
        "descriptor.buyerOwner" target.length)
  obtain ⟨extra, harray⟩ :=
    hExt.2.2.2 "descriptor.buyerOwner"
  have hsource : SourcePrefix
      "descriptor.buyerOwner" target τ := by
    exact sourcePrefix_of_extended_result
      "descriptor.buyerOwner" target extra τ
      (by simpa [target, htarget] using harray)
  refine ⟨τ, hrLarge, hsource,
    ?_, ?_, ?_⟩
  · rw [← hExt.1]
    exact hi'
  · rw [← hExt.2.1]
    simpa [small, truncateScratch] using hin'
  · rw [← hExt.2.2.1]
    simpa [small, truncateScratch] using hout'

end ThresholdMarketScale
end FairDivision.FE.Hardness
