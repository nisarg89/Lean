import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatArrayLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketWordWriterRAM

/-!
# FE threshold-market reduction from represented descriptor arrays

The first fixed IMP+ loop computes all three-value market tags from the
five numeric descriptor arrays. The second fixed program writes the exact
public FE bitstream. Their composition gives a charged graph-to-market
output phase once the numeric descriptors and market dimension have
been prepared.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def buildAndEmitMarketWord : Com :=
  .seq buildMarketTagArray emitMarketWord

theorem buildAndEmitMarketWord_spec
    (B : ℕ) (hB : 6 < B) (hnB : n < B)
    (hNB : s.marketSize G * s.marketSize G < B) :
    Spec B
      (fun σ =>
        s.FlatDescriptorArrays G hG σ ∧
        (σ.arrs "market.tags").length =
          s.marketSize G * s.marketSize G ∧
        σ.vars "market.count" =
          s.marketSize G * s.marketSize G ∧
        σ.vars "market.size" = s.marketSize G)
      buildAndEmitMarketWord
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (((4 * MarketNumericDecision.marketDecision.height + 28) +
          (20 + 2 * threeValueEntryBitBudget)) *
        (s.marketSize G * s.marketSize G) +
          80 * (s.marketSize G).size + 64) := by
  intro σ ⟨hflat, hlen, hcount, hsize⟩
  obtain ⟨υ, hrBuild, htags, _, _, houtBuild⟩ :=
    s.buildMarketTagArray_spec G hG B hB hnB hNB
      σ ⟨hflat, hlen, hcount⟩
  have hsizeυ : υ.vars "market.size" = s.marketSize G := by
    rw [hrBuild.frame_var "market.size" (by decide)]
    exact hsize
  obtain ⟨τ, hrEmit, houtEmit⟩ :=
    s.emitMarketWord_spec G hG B
      (by omega) hNB υ ⟨hsizeυ, htags⟩
  refine ⟨τ, ?_, ?_⟩
  · apply (hrBuild.seq hrEmit).mono
    ring_nf
    omega
  · simpa only [houtBuild] using houtEmit

end ThresholdMarketScale
end FairDivision.FE.Hardness
