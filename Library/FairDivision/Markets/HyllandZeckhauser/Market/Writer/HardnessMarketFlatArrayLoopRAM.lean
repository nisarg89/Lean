import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatArrayLoopStepRAM

/-!
# Complete costed FE market-tag array traversal

The fixed IMP+ loop fills exactly one tag for each row-major cell.
Starting from any preallocated tag array of the correct length, it
terminates with the precise semantic market table and leaves the source
descriptor arrays and output tape intact.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def buildMarketTagArray : Com :=
  .seq (.assign "market.cell" (.lit 0))
    (.while
      (.lt (.var "market.cell") (.var "market.count"))
      buildMarketStep)

theorem buildMarketTagArray_spec
    (B : ℕ) (hB : 6 < B) (hnB : n < B)
    (hNB : s.marketSize G * s.marketSize G < B) :
    Spec B
      (fun σ =>
        s.FlatDescriptorArrays G hG σ ∧
        (σ.arrs "market.tags").length =
          s.marketSize G * s.marketSize G ∧
        σ.vars "market.count" =
          s.marketSize G * s.marketSize G)
      buildMarketTagArray
      (fun σ τ =>
        τ.arrs "market.tags" = s.marketTagTable G hG ∧
        s.FlatDescriptorArrays G hG τ ∧
        τ.vars "market.count" =
          s.marketSize G * s.marketSize G ∧
        τ.out = σ.out)
      ((4 * MarketNumericDecision.marketDecision.height + 28) *
        (s.marketSize G * s.marketSize G) + 6) := by
  intro σ ⟨hflat, hlen, hcount⟩
  let N := s.marketSize G * s.marketSize G
  let I := s.MarketBuildInvariant G hG
  have hstep := s.buildMarketStep_spec G hG B hB hnB hNB
  have hle : ∀ ρ, I ρ → ρ.vars "market.cell" ≤ N := by
    intro ρ hI
    have h := hI.2.1.2.1
    simpa [I, N, s.marketTagTable_length G hG] using h
  have hlimit : ∀ ρ, I ρ → ρ.vars "market.count" = N := by
    intro ρ hI
    exact hI.2.2
  have hloop := Spec.forRangeZero
    "market.cell" "market.count" I N
    (4 * MarketNumericDecision.marketDecision.height + 24)
    hNB hle hlimit hstep
  have hpre : I (σ.setVar "market.cell" 0) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [I, FlatDescriptorArrays, Env.setVar] using hflat
    · have hlen' :
          (σ.arrs "market.tags").length =
            (s.marketTagTable G hG).length := by
        simpa only [s.marketTagTable_length G hG] using hlen
      simpa [I] using
        (PrefixFilled.zero
          (s.marketTagTable G hG)
          (σ.arrs "market.tags") hlen')
    · simpa [I, N, Env.setVar] using hcount
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  have hfull : τ.arrs "market.tags" =
      s.marketTagTable G hG := by
    apply PrefixFilled.finish
    simpa only [hidxτ, N, s.marketTagTable_length G hG]
      using hIτ.2.1
  refine ⟨τ, ?_, hfull, hIτ.1, hIτ.2.2, ?_⟩
  · simpa [buildMarketTagArray, N, Nat.add_assoc] using hr
  · exact hr.out_eq (by decide)

end ThresholdMarketScale
end FairDivision.FE.Hardness
