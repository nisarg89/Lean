import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerRAMExecution
import Mathlib.Tactic

/-!
# Graph/HZ answer command without a nested payload-length cell

The dimension-carrying outer tape already has a length cell supplied
by the RAM-to-TM2 input wrapper. After that wrapper reads two source
counts, the remaining tape begins directly with the canonical public
graph word and its framed HZ answer. The graph reader itself does not
need another length cell: it reads the graph header and dense edges,
leaving the answer frame for the fixed HZ decoder.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZNoInnerLengthGraphAnswerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZGraphWordPreprocessorRAM
open ThresholdMarketScale MarketLocalCountExpr

/-- One fixed graph-and-answer command, beginning immediately at the
public graph header. -/
def noInnerLengthGraphHZAnswerRAM
    (s : ThresholdMarketScale) : Com :=
  .seq (readGraphWordAndPrepareHZ s)
    (uniformTotalHZAnswerReductionRAM s)

/-- The exact graph/answer payload, without an inner length cell. -/
def graphHZPayloadNoInner
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) : List ℕ :=
  bitWords (thresholdGraphBits G) ++
    (bits.length :: bitWords bits)

/-- The no-inner-length command is the existing graph reader followed
by the existing all-word HZ answer decoder. All array and word bounds
are the same as for the length-framed command; only `startInput` has
been omitted. -/
theorem noInnerLengthGraphHZAnswerRAM_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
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
        σ.inp = graphHZPayloadNoInner G bits ∧
        σ.InpBounded B ∧
        s.GraphWordWorkspace G σ ∧
        σ.arrs "hz.price.s" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.n" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.d" =
          List.replicate (s.marketSize G) 0 ∧
        (σ.arrs "hz.highBases").length = n)
      (noInnerLengthGraphHZAnswerRAM s)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      (graphHZAnswerSourceCost s G bits) := by
  intro σ ⟨hinσ, hboundedσ, hwσ,
    hpsσ, hpnσ, hpdσ, hbaseσ⟩
  obtain ⟨υ, hrPrep, hdegreeυ, hgoodυ,
    hpriceCountυ, hbaseCountυ, hanswerCountυ,
    hallocCountυ, hinυ, houtυ⟩ :=
    (readGraphWordAndPrepareHZ_spec
      s G hG B (bits.length :: bitWords bits)
      hbinaryB hGraphB hB3
      hUniform hmarketB hmarketSquareB) σ
      ⟨by simpa [graphHZPayloadNoInner] using hinσ,
        hwσ⟩
  have hboundedυ : υ.InpBounded B := hrPrep.inpBounded hboundedσ
  have hpsυ : υ.arrs "hz.price.s" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrPrep.frame_arr "hz.price.s" (by
      change "hz.price.s" ∉ (readGraphWordAndPrepareHZ claimThreeReleaseScale).warrs
      decide)]
    exact hpsσ
  have hpnυ : υ.arrs "hz.price.n" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrPrep.frame_arr "hz.price.n" (by
      change "hz.price.n" ∉ (readGraphWordAndPrepareHZ claimThreeReleaseScale).warrs
      decide)]
    exact hpnσ
  have hpdυ : υ.arrs "hz.price.d" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrPrep.frame_arr "hz.price.d" (by
      change "hz.price.d" ∉ (readGraphWordAndPrepareHZ claimThreeReleaseScale).warrs
      decide)]
    exact hpdσ
  have hbaseυ :
      (υ.arrs "hz.highBases").length = n :=
    (MarketArrayLengthFrame.Run.array_length hrPrep "hz.highBases").trans hbaseσ
  obtain ⟨τ, hrAnswer, houtτ⟩ :=
    (uniformTotalHZAnswerReductionRAM_spec
      s G hG B bits
      (by omega) (by omega)
      hmarketB hmarketSquareB
      hparserB hB₀ hB₁ hB₂
      hlowerN hlowerD hscaleN hscaleD) υ
      ⟨hpsυ, hpnυ, hpdυ, hbaseυ,
        hdegreeυ, hgoodυ, hpriceCountυ,
        hbaseCountυ, hanswerCountυ,
        hallocCountυ, hinυ, hboundedυ⟩
  refine ⟨τ, ?_, ?_⟩
  · have hrun := hrPrep.seq hrAnswer
    have hcost :
        (((9 * (Nat.size n + 1) + 8) +
          (25 * Nat.size n + 22) + 2 + 4) +
          (12 * (n * n) + 6) + 2 +
          (graphMarketTablesCost s n +
            (12 * (n * n) + 10)) + 13) +
          (((11 * s.marketSize G + 9) +
            (19 * n + 6) + 24) +
            (500 * bits.length +
              500 * (s.marketSize G * s.marketSize G +
                s.marketSize G) + 100 +
              ((s.vertexInstructionBudget
                (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
              20)) ≤
          graphHZAnswerSourceCost s G bits := by
      dsimp [graphHZAnswerSourceCost]
      omega
    simpa [noInnerLengthGraphHZAnswerRAM,
      Nat.add_assoc] using hrun.mono hcost
  · change τ.out = σ.out ++ bitWords (offsetHZToThresholdAnswerWord s (thresholdGraphBits G, bits))
    rw [houtτ, houtυ]

end HZNoInnerLengthGraphAnswerRAM
end FairDivision.FE.Hardness
