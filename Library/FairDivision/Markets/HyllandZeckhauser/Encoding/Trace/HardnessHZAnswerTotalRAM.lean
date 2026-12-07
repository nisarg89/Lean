import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerSetupRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedAnswerRAM

/-!
# Complete physical-tape HZ answer reduction for FE Section 4

This composes the concrete decoder setup with the all-word guarded answer
machine. Its inputs are the physical length-prefixed HZ answer tape,
zeroed price and high-base memory, and the two graph tables already
constructed by the market preprocessing phase. Its output is exactly the
total Section 4 answer map, including empty output on malformed HZ words.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- One physical-tape program for setup, guarded record parsing, and
threshold-answer emission. -/
def totalHZAnswerReductionRAM : Com :=
  .seq (s.initializeHZAnswerDecoder G)
    (s.guardedThresholdAnswerRAM G hG)

/-- The complete FE answer reduction has an explicit polynomial
instruction allowance and exact all-word output semantics, conditional
only on the already prepared graph tables and a sufficiently large finite
machine word bound. -/
theorem totalHZAnswerReductionRAM_spec
    (B : ℕ) (bits : List Bool)
    (hB : 1 < B)
    (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B)
    (hparserB : 2 ^ (bits.length + 1) < B)
    (hB₀ :
      2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B)
    (hB₁ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hB₂ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hlowerN : s.lowerEndpoint.num.natAbs < B)
    (hlowerD : s.lowerEndpoint.den < B)
    (hscaleN : (2 * (s.k : ℚ)).num.natAbs < B)
    (hscaleD : (2 * (s.k : ℚ)).den < B) :
    Spec B
      (fun σ =>
        σ.arrs "hz.price.s" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.n" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.d" =
          List.replicate (s.marketSize G) 0 ∧
        (σ.arrs "hz.highBases").length = n ∧
        σ.arrs "graph.outdegree" =
          graphOutDegreeWords G ∧
        σ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (s.totalHZAnswerReductionRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      (((11 * s.marketSize G + 11) +
        (19 * n + 8) + 24 + 2) +
        (300 * bits.length +
          300 * (s.marketSize G * s.marketSize G +
            s.marketSize G) + 20 +
          ((s.vertexInstructionBudget
            (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
          20)) := by
  intro σ hpre
  obtain ⟨υ, hsetup, hpriceυ, hbasesυ,
    hconstυ, hcountυ, hinpυ, hremainingυ,
    hvalidυ, hboundedυ, houtυ⟩ :=
    s.initializeHZAnswerDecoder_spec G hG
      B bits hB hnB hmarketB
      hlowerN hlowerD hscaleN hscaleD
      σ hpre
  obtain ⟨τ, hanswer, houtτ⟩ :=
    s.guardedThresholdAnswerRAM_spec G hG
      B bits hparserB hB₀ hB₁ hB₂
      hmarketB (by omega)
      υ ⟨hpriceυ, hbasesυ, hconstυ,
        hcountυ, hinpυ, hremainingυ,
        hvalidυ, hboundedυ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [totalHZAnswerReductionRAM]
      using hsetup.seq hanswer
  · simpa only [houtυ] using houtτ

end ThresholdMarketScale
end FairDivision.FE.Hardness
