import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerInitRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZHighBasesRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZThresholdConstantsRAM

/-!
# Complete FE HZ-answer decoder setup

The physical answer tape begins with its length. The price arrays begin
zeroed, and the graph preprocessing arrays already contain the outgoing
degrees and global listed-good block starts. This setup fills canonical
zero denominators, reads the tape length, constructs all high-good block
bases, loads the four rational constants, and sets the source-vertex
count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open LiteralBitEmitterRAM HZAnswerInitRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Assemble the four concrete initialization phases before reading an
HZ price record. -/
def initializeHZAnswerDecoder : Com :=
  .seq (initializePriceAndInput (s.marketSize G))
    (.seq (s.buildHighBases (n := n))
      (.seq (s.initializeThresholdConstants)
        (.assign "answer.count" (.lit n))))

include hG in
/-- The concrete setup establishes every precondition of the all-word
answer decoder from zero-price memory and prepared graph arrays. -/
theorem initializeHZAnswerDecoder_spec
    (B : ℕ) (bits : List Bool)
    (hB : 1 < B)
    (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B)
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
      (s.initializeHZAnswerDecoder G)
      (fun σ τ =>
        Represents "hz.price"
          (List.replicate (s.marketSize G) 0) τ ∧
        τ.arrs "hz.highBases" =
          s.highBlockBaseArray G ∧
        CoordinateConstants s τ ∧
        τ.vars "answer.count" = n ∧
        τ.inp = bitWords bits ∧
        τ.vars "input.remaining" =
          (bitWords bits).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((11 * s.marketSize G + 11) +
        (19 * n + 8) + 24 + 2) := by
  intro σ ⟨hs, hn, hd, hbaseLen,
    hdegree, hgood, hinp, hbounded⟩
  obtain ⟨υ, hinit, hpriceυ, hinpυ,
    hremainingυ, hvalidυ, hboundedυ,
    houtυ⟩ :=
    initializePriceAndInput_spec B
      (s.marketSize G) bits hB hmarketB
      σ ⟨hs, hn, hd, hinp, hbounded⟩
  have hInitArrays : (initializePriceAndInput (s.marketSize G)).warrs =
      ["hz.price.d"] := rfl
  have hbaseLenυ :
      (υ.arrs "hz.highBases").length = n := by
    rw [hinit.frame_arr "hz.highBases" (by rw [hInitArrays]; decide)]
    exact hbaseLen
  have hdegreeυ : υ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [hinit.frame_arr "graph.outdegree" (by rw [hInitArrays]; decide)]
    exact hdegree
  have hgoodυ : υ.arrs "market.goodPrefix" =
      s.goodBlockPrefixWords G := by
    rw [hinit.frame_arr "market.goodPrefix" (by rw [hInitArrays]; decide)]
    exact hgood
  obtain ⟨θ, hbaseRun, hbasesθ, _, _,
    hinpθ, houtθ⟩ :=
    s.buildHighBases_spec G hG B hnB hmarketB
      υ ⟨hdegreeυ, hgoodυ, hbaseLenυ⟩
  have hBaseArrays : (s.buildHighBases (n := n)).warrs =
      ["hz.highBases", "hz.highBases"] := rfl
  have hBaseVars : (s.buildHighBases (n := n)).wvars =
      ["hz.base.count", "hz.base.i", "hz.base.i"] := rfl
  have hConstantArrays : s.initializeThresholdConstants.warrs = [] := rfl
  have hConstantVars : s.initializeThresholdConstants.wvars =
      ["threshold.lower.s", "threshold.lower.n", "threshold.lower.d",
       "threshold.scale.s", "threshold.scale.n", "threshold.scale.d",
       "threshold.zero.s", "threshold.zero.n", "threshold.zero.d",
       "threshold.one.s", "threshold.one.n", "threshold.one.d"] := rfl
  have hpriceθ : Represents "hz.price"
      (List.replicate (s.marketSize G) 0) θ := by
    rcases hpriceυ with ⟨hps, hpn, hpd⟩
    simp only [Represents, String.reduceAppend] at hps hpn hpd ⊢
    exact ⟨by rw [hbaseRun.frame_arr "hz.price.s"
        (by rw [hBaseArrays]; decide)]; exact hps,
      by rw [hbaseRun.frame_arr "hz.price.n"
        (by rw [hBaseArrays]; decide)]; exact hpn,
      by rw [hbaseRun.frame_arr "hz.price.d"
        (by rw [hBaseArrays]; decide)]; exact hpd⟩
  have hremainingθ : θ.vars "input.remaining" =
      (bitWords bits).length := by
    rw [hbaseRun.frame_var "input.remaining"
      (by rw [hBaseVars]; decide)]
    exact hremainingυ
  have hvalidθ : θ.vars "input.valid" = 1 := by
    rw [hbaseRun.frame_var "input.valid"
      (by rw [hBaseVars]; decide)]
    exact hvalidυ
  obtain ⟨ρ, hconstRun, hconstρ,
    hinpρ, houtρ⟩ :=
    s.initializeThresholdConstants_spec B hB
      hlowerN hlowerD hscaleN hscaleD
      θ trivial
  have hpriceρ : Represents "hz.price"
      (List.replicate (s.marketSize G) 0) ρ := by
    have harr : ρ.arrs = θ.arrs :=
      hconstRun.frame_arrs_eqOn hConstantArrays
    simpa [Represents, harr] using hpriceθ
  have hbasesρ : ρ.arrs "hz.highBases" =
      s.highBlockBaseArray G := by
    rw [hconstRun.frame_arr "hz.highBases"
      (by rw [hConstantArrays]; decide)]
    exact hbasesθ
  have hremainingρ : ρ.vars "input.remaining" =
      (bitWords bits).length := by
    rw [hconstRun.frame_var "input.remaining"
      (by rw [hConstantVars]; decide)]
    exact hremainingθ
  have hvalidρ : ρ.vars "input.valid" = 1 := by
    rw [hconstRun.frame_var "input.valid"
      (by rw [hConstantVars]; decide)]
    exact hvalidθ
  let τ := ρ.setVar "answer.count" n
  have hcountRun : Run B
      (.assign "answer.count" (.lit n)) ρ τ 2 := by
    simpa [τ] using
      (Run.assign (evalB_lit (B := B) (σ := ρ)
        (by omega : n < B)))
  have hpriceτ : Represents "hz.price"
      (List.replicate (s.marketSize G) 0) τ := by
    simpa [τ, Represents] using hpriceρ
  have hbasesτ : τ.arrs "hz.highBases" =
      s.highBlockBaseArray G := by
    simpa [τ] using hbasesρ
  have hconstτ : CoordinateConstants s τ := by
    rcases hconstρ with ⟨hl, hs, hz, ho⟩
    have hCountVars : (Com.assign "answer.count" (.lit n)).wvars =
        ["answer.count"] := rfl
    exact ⟨value_frame hcountRun
      (by rw [hCountVars]; decide) (by rw [hCountVars]; decide)
      (by rw [hCountVars]; decide) hl,
      value_frame hcountRun
        (by rw [hCountVars]; decide) (by rw [hCountVars]; decide)
        (by rw [hCountVars]; decide) hs,
      value_frame hcountRun
        (by rw [hCountVars]; decide) (by rw [hCountVars]; decide)
        (by rw [hCountVars]; decide) hz,
      value_frame hcountRun
        (by rw [hCountVars]; decide) (by rw [hCountVars]; decide)
        (by rw [hCountVars]; decide) ho⟩
  have hrun : Run B
      (s.initializeHZAnswerDecoder G) σ τ
      ((11 * s.marketSize G + 11) +
        (19 * n + 8) + 24 + 2) := by
    simpa [initializeHZAnswerDecoder,
      Nat.add_assoc] using
      hinit.seq (hbaseRun.seq
        (hconstRun.seq hcountRun))
  refine ⟨τ, hrun, hpriceτ, hbasesτ,
    hconstτ, by simp [τ], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcountRun.frame_inp (by simp [Com.reads]),
      hinpρ, hinpθ, hinpυ]
  · rw [hcountRun.frame_var "input.remaining"
      (by change "input.remaining" ∉ ["answer.count"]; decide)]
    exact hremainingρ
  · rw [hcountRun.frame_var "input.valid"
      (by change "input.valid" ∉ ["answer.count"]; decide)]
    exact hvalidρ
  · exact hrun.inpBounded hbounded
  · rw [hcountRun.out_eq (by simp [Com.NoWrite]),
      houtρ, houtθ, houtυ]

end ThresholdMarketScale
end FairDivision.FE.Hardness
