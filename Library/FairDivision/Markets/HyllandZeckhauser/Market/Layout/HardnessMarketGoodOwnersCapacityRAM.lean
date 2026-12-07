import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodOwnersRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketScratchCapacity
import Mathlib.Tactic

/-!
# Listed-good owner writer on a uniform physical scratch array

The repeated current-vertex owner word fills only the logical local
good extent. The larger physical scratch array is replayed with the
same successful trace and leaves a readable logical prefix.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM MarketScratchCapacity

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

theorem writeGoodOwners_capacity
    (B : ℕ) (hnB : n < B)
    (hN : (s.goodBlockOwnerWords G v).length < B)
    (σ : Env)
    (hcapacity :
      (s.goodBlockOwnerWords G v).length ≤
        (σ.arrs "descriptor.goodOwner").length)
    (hcount : σ.vars "market.gcount" =
      s.listedGoodsAt (G.outNeighbors v).card)
    (hvertex : σ.vars "market.v" = v.val) :
    ∃ τ, Run B (writeGoodOwners) σ τ
      (11 * s.listedGoodsAt
        (G.outNeighbors v).card + 10) ∧
      SourcePrefix "descriptor.goodOwner"
        (s.goodBlockOwnerWords G v) τ ∧
      τ.vars "descriptor.i" =
        s.listedGoodsAt (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let target := s.goodBlockOwnerWords G v
  let small := truncateScratch σ
    "descriptor.goodOwner" target.length
  have hlen :
      (small.arrs "descriptor.goodOwner").length =
        target.length :=
    truncateScratch_length σ
      "descriptor.goodOwner" target.length hcapacity
  obtain ⟨small', hrSmall, htarget,
      hi', hin', hout'⟩ :=
    s.writeGoodOwners_run G v B hnB hN
      small
      (by simpa [small, truncateScratch] using hcount)
      (by simpa [small, truncateScratch] using hvertex)
      hlen
  obtain ⟨τ, hrLarge, hExt⟩ :=
    FairDivision.FE.sparseRun_extend_arrays
      hrSmall (truncateScratch_extension σ
        "descriptor.goodOwner" target.length)
  obtain ⟨extra, harray⟩ :=
    hExt.2.2.2 "descriptor.goodOwner"
  have hsource : SourcePrefix
      "descriptor.goodOwner" target τ := by
    exact sourcePrefix_of_extended_result
      "descriptor.goodOwner" target extra τ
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
