import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerUniformSetupComposition
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUniformGuardedAnswerRAM
import Lax109476Proofs.RamAutomaticLayout

/-!
# One fixed physical HZ-answer decoder

The graph preprocessing phase supplies four count registers and three
arrays. The command here then initializes the price and high-base arrays,
validates the complete HZ record, and emits the FE threshold word. Its
syntax is independent of the graph, market size, and answer length.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZAnswerUniformSetupRAM

/-- Graph-independent answer program at an arbitrary fixed scale. -/
def uniformTotalHZAnswerReductionRAM
    (s : ThresholdMarketScale) : Com :=
  .seq (uniformInitializeHZAnswerDecoder s)
    (uniformGuardedThresholdAnswerRAM s)

/-- Exact all-word correctness of the single fixed command after graph
preprocessing. The input word may be malformed; the public decoder and
program then both emit the empty word. -/
theorem uniformTotalHZAnswerReductionRAM_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hB : 1 < B)
    (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B)
    (hmarketSqB :
      s.marketSize G * s.marketSize G < B)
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
        σ.vars "hz.price.count" = s.marketSize G ∧
        σ.vars "hz.base.count" = n ∧
        σ.vars "answer.count" = n ∧
        σ.vars "hz.alloc.count" =
          s.marketSize G * s.marketSize G ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (uniformTotalHZAnswerReductionRAM s)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      (((11 * s.marketSize G + 9) +
        (19 * n + 6) + 24) +
        (500 * bits.length +
          500 * (s.marketSize G * s.marketSize G +
            s.marketSize G) + 100 +
          ((s.vertexInstructionBudget
            (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
          20)) := by
  intro σ hpre
  obtain ⟨υ, hsetup, hpriceυ, hbasesυ,
    hconstυ, hpriceCountυ, hcountυ,
    hallocCountυ, hinpυ, hremainingυ,
    hvalidυ, hboundedυ, houtυ⟩ :=
    uniformInitializeHZAnswerDecoder_spec
      s G hG B bits hB hnB hmarketB
      hlowerN hlowerD hscaleN hscaleD
      σ hpre
  obtain ⟨τ, hanswer, houtτ⟩ :=
    s.uniformGuardedThresholdAnswerRAM_spec G hG
      B bits hparserB hB₀ hB₁ hB₂
      hmarketB hmarketSqB (by omega)
      υ ⟨hpriceυ, hbasesυ, hconstυ,
        hcountυ, hpriceCountυ, hallocCountυ,
        hinpυ, hremainingυ, hvalidυ,
        hboundedυ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [uniformTotalHZAnswerReductionRAM]
      using hsetup.seq hanswer
  · change τ.out = σ.out ++ bitWords
      (offsetHZToThresholdAnswerWord s (thresholdGraphBits G, bits))
    rw [houtτ, houtυ]

/-- The single closed answer decoder at the released FE market scale. -/
def releaseHZAnswerReductionRAM : Com :=
  uniformTotalHZAnswerReductionRAM claimThreeReleaseScale

/-- Its array and register layout is automatic and fixed once for all
source instances and HZ answers. -/
def releaseHZAnswerLayout : Lax808846Proofs.Compile.Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    releaseHZAnswerReductionRAM

theorem releaseHZAnswerLayout_ok :
    Lax808846Proofs.Compile.Com.Ok releaseHZAnswerLayout
      releaseHZAnswerReductionRAM := by
  exact Lax109476Proofs.RamAutomaticLayout.layout_ok
    releaseHZAnswerReductionRAM

end ThresholdMarketScale
end FairDivision.FE.Hardness
