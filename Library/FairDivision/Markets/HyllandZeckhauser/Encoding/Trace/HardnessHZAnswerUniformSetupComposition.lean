import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerUniformSetupRAM

/-!
# Complete fixed FE HZ answer setup

All graph and market dimensions arrive in registers prepared by the graph
producer. The command below contains no literal chosen from the source
instance and is shared by every admissible graph at the release scale.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAnswerUniformSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open LiteralBitEmitterRAM
open ThresholdMarketScale

/-- One fixed setup program, with price and vertex counts read from the
preprocessing registers. -/
def uniformInitializeHZAnswerDecoder
    (s : ThresholdMarketScale) : Com :=
  .seq uniformPriceAndInputInit
    (.seq (uniformHighBaseCore s)
      (s.initializeThresholdConstants))

/-- Exact setup behavior for the one fixed command. The precomputed
`A²` allocation count is preserved for the next record traversal. -/
theorem uniformInitializeHZAnswerDecoder_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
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
        σ.vars "hz.price.count" = s.marketSize G ∧
        σ.vars "hz.base.count" = n ∧
        σ.vars "answer.count" = n ∧
        σ.vars "hz.alloc.count" =
          s.marketSize G * s.marketSize G ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (uniformInitializeHZAnswerDecoder s)
      (fun σ τ =>
        Represents "hz.price"
          (List.replicate (s.marketSize G) 0) τ ∧
        τ.arrs "hz.highBases" =
          s.highBlockBaseArray G ∧
        CoordinateConstants s τ ∧
        τ.vars "hz.price.count" = s.marketSize G ∧
        τ.vars "answer.count" = n ∧
        τ.vars "hz.alloc.count" =
          s.marketSize G * s.marketSize G ∧
        τ.inp = bitWords bits ∧
        τ.vars "input.remaining" =
          (bitWords bits).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((11 * s.marketSize G + 9) +
        (19 * n + 6) + 24) := by
  intro σ ⟨hs, hn, hd, hbaseLen,
    hdegree, hgood, hpriceCount,
    hbaseCount, hanswerCount, hallocCount,
    hinp, hbounded⟩
  obtain ⟨υ, hinit, hpriceυ, hinpυ,
    hremainingυ, hvalidυ, hpriceCountυ,
    hboundedυ, houtυ⟩ :=
    uniformPriceAndInputInit_spec B
      (s.marketSize G) bits hB hmarketB
      σ ⟨hpriceCount, hs, hn, hd,
        hinp, hbounded⟩
  have hbaseLenυ :
      (υ.arrs "hz.highBases").length = n := by
    rw [hinit.frame_arr "hz.highBases" (by decide)]
    exact hbaseLen
  have hdegreeυ : υ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [hinit.frame_arr "graph.outdegree" (by decide)]
    exact hdegree
  have hgoodυ : υ.arrs "market.goodPrefix" =
      s.goodBlockPrefixWords G := by
    rw [hinit.frame_arr "market.goodPrefix" (by decide)]
    exact hgood
  have hbaseCountυ : υ.vars "hz.base.count" = n := by
    rw [hinit.frame_var "hz.base.count" (by decide)]
    exact hbaseCount
  obtain ⟨θ, hbaseRun, hbasesθ, _, _, _,
    hinpθ, houtθ⟩ :=
    uniformHighBaseCore_spec s G hG
      B hnB hmarketB υ
      ⟨hdegreeυ, hgoodυ, hbaseLenυ,
        hbaseCountυ⟩
  have hBaseArrays : (uniformHighBaseCore s).warrs = ["hz.highBases", "hz.highBases"] := rfl
  have hBaseVars : (uniformHighBaseCore s).wvars = ["hz.base.i", "hz.base.i"] := rfl
  have hConstantArrays : (s.initializeThresholdConstants).warrs = [] := rfl
  have hConstantVars : (s.initializeThresholdConstants).wvars =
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
  have hpriceCountρ : ρ.vars "hz.price.count" =
      s.marketSize G := by
    rw [hconstRun.frame_var "hz.price.count"
      (by rw [hConstantVars]; decide), hbaseRun.frame_var
        "hz.price.count" (by rw [hBaseVars]; decide)]
    exact hpriceCountυ
  have hanswerCountρ : ρ.vars "answer.count" = n := by
    rw [hconstRun.frame_var "answer.count"
      (by rw [hConstantVars]; decide), hbaseRun.frame_var
        "answer.count" (by rw [hBaseVars]; decide),
      hinit.frame_var "answer.count"
        (by decide)]
    exact hanswerCount
  have hallocCountρ : ρ.vars "hz.alloc.count" =
      s.marketSize G * s.marketSize G := by
    rw [hconstRun.frame_var "hz.alloc.count"
      (by rw [hConstantVars]; decide), hbaseRun.frame_var
        "hz.alloc.count" (by rw [hBaseVars]; decide),
      hinit.frame_var "hz.alloc.count"
        (by decide)]
    exact hallocCount
  have hrun : Run B
      (uniformInitializeHZAnswerDecoder s) σ ρ
      ((11 * s.marketSize G + 9) +
        (19 * n + 6) + 24) := by
    simpa [uniformInitializeHZAnswerDecoder,
      Nat.add_assoc] using
      hinit.seq (hbaseRun.seq hconstRun)
  refine ⟨ρ, hrun, hpriceρ, hbasesρ,
    hconstρ, hpriceCountρ, hanswerCountρ,
    hallocCountρ, ?_, hremainingρ,
    hvalidρ, hrun.inpBounded hbounded, ?_⟩
  · rw [hinpρ, hinpθ, hinpυ]
  · rw [houtρ, houtθ, houtυ]

end HZAnswerUniformSetupRAM
end FairDivision.FE.Hardness
