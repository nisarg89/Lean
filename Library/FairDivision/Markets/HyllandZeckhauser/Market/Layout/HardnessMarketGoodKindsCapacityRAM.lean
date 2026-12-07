import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodKindsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketScratchCapacity
import Mathlib.Tactic

/-!
# Listed-good kind writer on a uniform physical scratch array

The five local good groups occupy the logical prefix of one fixed
scratch array. Replaying the exact-size group proof on that larger
array preserves its cost and gives the prefix consumed by the global
good-kind copy.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM MarketScratchCapacity
open MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

theorem writeGoodKinds_capacity
    (B h o : ℕ)
    (ho : o = (G.outNeighbors v).card)
    (hN : (s.goodBlockKindWords G v).length < B)
    (σ : Env)
    (hcapacity :
      (s.goodBlockKindWords G v).length ≤
        (σ.arrs "descriptor.goodKind").length)
    (hcursor : σ.vars "descriptor.i" = 0)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B) :
    ∃ τ, Run B (s.writeGoodKinds) σ τ
      (s.goodKindsCost G v) ∧
      SourcePrefix "descriptor.goodKind"
        (s.goodBlockKindWords G v) τ ∧
      τ.vars "descriptor.i" =
        (s.goodBlockKindWords G v).length ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let target := s.goodBlockKindWords G v
  let small := truncateScratch σ
    "descriptor.goodKind" target.length
  have hlen :
      (small.arrs "descriptor.goodKind").length =
        target.length :=
    truncateScratch_length σ
      "descriptor.goodKind" target.length hcapacity
  obtain ⟨small', hrSmall, htarget,
      hi', hh', ho', hin', hout'⟩ :=
    s.writeGoodKinds_run G v B h o
      ho hN small hlen
      (by simpa [small, truncateScratch] using hcursor)
      (by simpa [small, truncateScratch] using hdegreeIn)
      (by simpa [small, truncateScratch] using hdegreeOut)
      hh2 ho2 hUniform
  obtain ⟨τ, hrLarge, hExt⟩ :=
    FairDivision.FE.sparseRun_extend_arrays
      hrSmall (truncateScratch_extension σ
        "descriptor.goodKind" target.length)
  obtain ⟨extra, harray⟩ :=
    hExt.2.2.2 "descriptor.goodKind"
  have hsource : SourcePrefix
      "descriptor.goodKind" target τ := by
    exact sourcePrefix_of_extended_result
      "descriptor.goodKind" target extra τ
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
    simpa [small, truncateScratch] using hin'
  · rw [← hExt.2.2.1]
    simpa [small, truncateScratch] using hout'

end ThresholdMarketScale
end FairDivision.FE.Hardness
