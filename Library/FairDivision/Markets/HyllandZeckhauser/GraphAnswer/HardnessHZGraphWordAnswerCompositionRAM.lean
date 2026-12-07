import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordPreprocessorRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUniformAnswerTotalRAM
import Lax109476Proofs.RamAutomaticLayout

/-!
# Public graph word followed by an arbitrary HZ answer word

One fixed IMP+ command reads the public graph bits, prepares the market
prefixes, then applies the fixed HZ answer decoder. Its two physical frames
are explicit: the first length word covers the graph-plus-answer payload,
while the second length word begins the HZ answer after the graph field.
This is the RAM-side composition needed after the Pure-Circuit gadget
producer has emitted a public graph word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGraphWordPreprocessorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr
open LiteralBitEmitterRAM
open ThresholdMarketScale

/-- The command itself mentions only the released scale, never a source
graph, graph dimension, market size, or answer word. -/
def physicalGraphHZAnswerReductionRAM
    (s : ThresholdMarketScale) : Com :=
  .seq (physicalGraphWordAndPrepareHZ s)
    (uniformTotalHZAnswerReductionRAM s)

/-- Exact behavior on every Boolean HZ answer word appended to the
canonical public graph word. Malformed HZ records follow the public
empty-output convention of `offsetHZToThresholdAnswerWord`. -/
theorem physicalGraphHZAnswerReductionRAM_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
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
    let x := bitWords (thresholdGraphBits G) ++
      (bits.length :: bitWords bits)
    Spec B
      (fun σ =>
        σ.inp = x.length :: x ∧
        σ.InpBounded B ∧
        s.GraphWordWorkspace G σ ∧
        σ.arrs "hz.price.s" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.n" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.d" =
          List.replicate (s.marketSize G) 0 ∧
        (σ.arrs "hz.highBases").length = n)
      (physicalGraphHZAnswerReductionRAM s)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      ((3 + (((9 * (Nat.size n + 1) + 8) +
        (25 * Nat.size n + 22) + 2 + 4) +
        (12 * (n * n) + 6) + 2 +
        (graphMarketTablesCost s n +
          (12 * (n * n) + 10)) + 13)) +
        (((11 * s.marketSize G + 9) +
          (19 * n + 6) + 24) +
          (500 * bits.length +
            500 * (s.marketSize G * s.marketSize G +
              s.marketSize G) + 100 +
            ((s.vertexInstructionBudget
              (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
            20))) := by
  dsimp only
  intro σ ⟨hinσ, hboundedσ, hwσ,
    hpsσ, hpnσ, hpdσ, hbaseσ⟩
  obtain ⟨υ, hrPrep, hdegreeυ, hgoodυ,
    hpriceCountυ, hbaseCountυ, hanswerCountυ,
    hallocCountυ, hinυ, hboundedυ, houtυ⟩ :=
    (physicalGraphWordAndPrepareHZ_spec
      s G hG B bits hbinaryB hGraphB
      hUniform hmarketB hmarketSquareB) σ
      ⟨hinσ, hboundedσ, hwσ⟩
  have hpsυ : υ.arrs "hz.price.s" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrPrep.frame_arr "hz.price.s" (by
      change "hz.price.s" ∉ (physicalGraphWordAndPrepareHZ claimThreeReleaseScale).warrs
      decide)]
    exact hpsσ
  have hpnυ : υ.arrs "hz.price.n" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrPrep.frame_arr "hz.price.n" (by
      change "hz.price.n" ∉ (physicalGraphWordAndPrepareHZ claimThreeReleaseScale).warrs
      decide)]
    exact hpnσ
  have hpdυ : υ.arrs "hz.price.d" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrPrep.frame_arr "hz.price.d" (by
      change "hz.price.d" ∉ (physicalGraphWordAndPrepareHZ claimThreeReleaseScale).warrs
      decide)]
    exact hpdσ
  have hbaseυ : (υ.arrs "hz.highBases").length = n :=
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
  · simpa [physicalGraphHZAnswerReductionRAM,
      Nat.add_assoc] using hrPrep.seq hrAnswer
  · change τ.out = σ.out ++ _
    rw [houtτ, houtυ]

/-- The release build uses a single closed command and automatic,
input-independent register/array layout. -/
def releaseGraphHZAnswerReductionRAM : Com :=
  physicalGraphHZAnswerReductionRAM claimThreeReleaseScale

def releaseGraphHZAnswerLayout : Lax808846Proofs.Compile.Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    releaseGraphHZAnswerReductionRAM

theorem releaseGraphHZAnswerLayout_ok :
    Lax808846Proofs.Compile.Com.Ok releaseGraphHZAnswerLayout
      releaseGraphHZAnswerReductionRAM := by
  exact Lax109476Proofs.RamAutomaticLayout.layout_ok
    releaseGraphHZAnswerReductionRAM

end HZGraphWordPreprocessorRAM
end FairDivision.FE.Hardness
