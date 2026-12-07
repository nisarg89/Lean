import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthDecoderRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWordTotalRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphLengthGuardRAM
import Mathlib.Tactic

/-!
# Positive graph-length branch of the dimension-carrying answer decoder

The prefix retains both circuit dimensions in registers and output,
then passes the untouched canonical graph word and HZ frame to the
shared total degree-guarded backend. This proof treats admissible and
degree-invalid graphs uniformly; only the backend selects the answer
bits or empty threshold suffix.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthDecoderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open HZGraphWordPreprocessorRAM
open HZGuardedGraphBackendRAM
open GraphWordAdmissibilityGuardRAM MarketLocalCountExpr

/-- Exact positive-length physical run on any canonical dense graph
word, regardless of the graph degree promise. -/
theorem dimensionGraphLength_positive_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (bits : List Bool)
    (d₀ d₁ B : ℕ)
    (hB : 3 < B)
    (hd₀ : d₀ < B) (hd₁ : d₁ < B)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hacceptedBounds : ∀ hG : G.IsAdmissible,
      uniformCountBound s ≤ B ∧
      s.marketSize G < B ∧
      s.marketSize G * s.marketSize G < B ∧
      2 ^ (bits.length + 1) < B ∧
      2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B ∧
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B ∧
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B ∧
      s.lowerEndpoint.num.natAbs < B ∧
      s.lowerEndpoint.den < B ∧
      (2 * (s.k : ℚ)).num.natAbs < B ∧
      (2 * (s.k : ℚ)).den < B)
    (σ : Env)
    (hinσ : σ.inp =
      (dimensionGraphLengthInputWords G bits d₀ d₁).length ::
        dimensionGraphLengthInputWords G bits d₀ d₁)
    (hboundedσ : σ.InpBounded B)
    (hwGuardσ : GuardWorkspace G σ)
    (hacceptedσ : ∀ hG : G.IsAdmissible,
      s.GraphWordWorkspace G σ ∧
      σ.arrs "hz.price.s" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.n" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.d" =
        List.replicate (s.marketSize G) 0 ∧
      (σ.arrs "hz.highBases").length = n) :
    ∃ τ, Run B
        (dimensionGraphLengthGuardedDecoder s)
        σ τ
        (14 + readGraphWordAndCheckCost n +
          acceptedGraphHZBackendCost s G bits + 5) ∧
      τ.out = σ.out ++
        dimensionGraphLengthOutputWords s G bits d₀ d₁ := by
  classical
  let graphWords := bitWords (thresholdGraphBits G)
  let graphLength := graphWords.length
  let payload := graphHZPhysicalPayload G bits
  let xs := dimensionGraphLengthInputWords G bits d₀ d₁
  have hpositive : 0 < graphLength := by
    simpa [graphLength, graphWords] using
      HZGraphLengthGuardRAM.canonicalGraphWord_positive G
  have hgraphLengthB : graphLength < B :=
    hboundedσ graphLength (by
      rw [hinσ]
      simp [xs, dimensionGraphLengthInputWords,
        graphLength, graphWords])
  obtain ⟨υ, hrStart, hinυ, _, _, _, _⟩ :=
    (startInput_spec B xs (by omega)) σ
      ⟨hinσ, hboundedσ⟩
  have hinυ' : υ.inp =
      d₀ :: d₁ :: graphLength :: payload := by
    simpa [xs, dimensionGraphLengthInputWords,
      graphLength, graphWords, payload] using hinυ
  let θ : Env :=
    { υ.setVar "carry.source.count" d₀ with
      inp := d₁ :: graphLength :: payload }
  have hrSource : Run B
      (.read "carry.source.count") υ θ 1 := by
    simpa [θ] using Run.read hinυ'
  let ρ : Env :=
    { θ.setVar "carry.coord.count" d₁ with
      inp := graphLength :: payload }
  have hrCoord : Run B
      (.read "carry.coord.count") θ ρ 1 := by
    simpa [ρ] using (Run.read
      (show θ.inp = d₁ :: graphLength :: payload by rfl))
  let ξ : Env :=
    { ρ.setVar "graph.word.length" graphLength with
      inp := payload }
  have hrLength : Run B
      (.read "graph.word.length") ρ ξ 1 := by
    simpa [ξ] using (Run.read
      (show ρ.inp = graphLength :: payload by rfl))
  have hsourceξ : ξ.vars "carry.source.count" = d₀ := by
    rw [hrLength.frame_var "carry.source.count" (by decide),
      hrCoord.frame_var "carry.source.count" (by decide)]
    simp [θ, Env.setVar]
  have hcoordξ : ξ.vars "carry.coord.count" = d₁ := by
    rw [hrLength.frame_var "carry.coord.count" (by decide)]
    simp [ρ, Env.setVar]
  have hlengthξ : ξ.vars "graph.word.length" =
      graphLength := by simp [ξ, Env.setVar]
  have hcond :
      (Cond.lt (.lit 0)
        (.var "graph.word.length")).evalB B ξ =
          some true := by
    simpa [hlengthξ, hpositive] using
      (evalB_condLt
        (evalB_lit (by omega : 0 < B))
        (evalB_var (B := B) (σ := ξ) (x := "graph.word.length")
          (by simpa only [hlengthξ] using hgraphLengthB)))
  have hsourceEval :
      (Expr.var "carry.source.count").evalB B ξ =
        some d₀ := by
    simpa only [hsourceξ] using
      (evalB_var (B := B) (σ := ξ) (x := "carry.source.count")
        (by simpa only [hsourceξ] using hd₀))
  let κ : Env := { ξ with out := ξ.out ++ [d₀] }
  have hrWriteSource : Run B
      (.write (.var "carry.source.count")) ξ κ 2 := by
    simpa [κ, Expr.size] using Run.write hsourceEval
  have hcoordκ : κ.vars "carry.coord.count" = d₁ := by
    simpa [κ] using hcoordξ
  have hcoordEval :
      (Expr.var "carry.coord.count").evalB B κ =
        some d₁ := by
    simpa only [hcoordκ] using
      (evalB_var (B := B) (σ := κ) (x := "carry.coord.count")
        (by simpa only [hcoordκ] using hd₁))
  let carried : Env := { κ with out := κ.out ++ [d₁] }
  have hrWriteCoord : Run B
      (.write (.var "carry.coord.count")) κ carried 2 := by
    simpa [carried, Expr.size] using Run.write hcoordEval
  have hprefix : Run B
      (.seq startInput
        (.seq (.read "carry.source.count")
          (.seq (.read "carry.coord.count")
            (.seq (.read "graph.word.length")
              (.seq (.write (.var "carry.source.count"))
                (.write (.var "carry.coord.count")))))))
      σ carried 10 := by
    simpa [Nat.add_assoc] using
      hrStart.seq (hrSource.seq
        (hrCoord.seq (hrLength.seq
          (hrWriteSource.seq hrWriteCoord))))
  have hboundedCarried : carried.InpBounded B :=
    hprefix.inpBounded hboundedσ
  have hinCarried : carried.inp =
      bitWords (thresholdGraphBits G) ++
        (bits.length :: bitWords bits) := by
    simp [carried, κ, ξ, payload,
      graphHZPhysicalPayload]
  have hwGuardCarried : GuardWorkspace G carried := by
    rcases hwGuardσ with ⟨he, ho, ht, hd, hou, hi⟩
    exact ⟨(MarketArrayLengthFrame.Run.array_length hprefix "graph.edges").trans he,
      (MarketArrayLengthFrame.Run.array_length hprefix "graph.original").trans ho,
      (MarketArrayLengthFrame.Run.array_length hprefix "graph.transpose").trans ht,
      (MarketArrayLengthFrame.Run.array_length hprefix "graph.degree").trans hd,
      (MarketArrayLengthFrame.Run.array_length hprefix "graph.outdegree").trans hou,
      (MarketArrayLengthFrame.Run.array_length hprefix "graph.indegree").trans hi⟩
  have hacceptedCarried : ∀ hG : G.IsAdmissible,
      s.GraphWordWorkspace G carried ∧
      carried.arrs "hz.price.s" =
        List.replicate (s.marketSize G) 0 ∧
      carried.arrs "hz.price.n" =
        List.replicate (s.marketSize G) 0 ∧
      carried.arrs "hz.price.d" =
        List.replicate (s.marketSize G) 0 ∧
      (carried.arrs "hz.highBases").length = n := by
    intro hG
    rcases hacceptedσ hG with
      ⟨hw, hps, hpn, hpd, hbase⟩
    exact ⟨s.GraphWordWorkspace_of_run G hprefix hw,
      (hprefix.frame_arr "hz.price.s" (by decide)).trans hps,
      (hprefix.frame_arr "hz.price.n" (by decide)).trans hpn,
      (hprefix.frame_arr "hz.price.d" (by decide)).trans hpd,
      (MarketArrayLengthFrame.Run.array_length hprefix "hz.highBases").trans hbase⟩
  obtain ⟨τ, hrBackend, houtBackend⟩ :
      ∃ τ, Run B (guardedGraphWordHZAnswerRAM s)
          carried τ (readGraphWordAndCheckCost n +
            acceptedGraphHZBackendCost s G bits + 5) ∧
        τ.out = carried.out ++ guardedThresholdAnswerWords
          s G bits := by
    by_cases hG : G.IsAdmissible
    · rcases hacceptedBounds hG with
        ⟨hUniform, hmarketB, hmarketSquareB,
          hparserB, hB₀, hB₁, hB₂,
          hlowerN, hlowerD, hscaleN, hscaleD⟩
      rcases hacceptedCarried hG with
        ⟨hw, hps, hpn, hpd, hbase⟩
      obtain ⟨τ, hr, hout⟩ :=
        guardedGraphWordHZAnswer_accept_run
          s G hG B bits hbinaryB hGraphB hB
          hUniform hmarketB hmarketSquareB
          hparserB hB₀ hB₁ hB₂
          hlowerN hlowerD hscaleN hscaleD
          carried hinCarried hboundedCarried hw hps hpn hpd hbase
      refine ⟨τ, hr, ?_⟩
      simpa [guardedThresholdAnswerWords, hG] using hout
    · obtain ⟨τ, hr, hout, _⟩ :=
        guardedGraphWordHZAnswer_reject_run
          s G hG B bits hbinaryB hGraphB hB
          carried hinCarried hwGuardCarried
      refine ⟨τ, hr.mono (by omega), ?_⟩
      simpa [guardedThresholdAnswerWords, hG] using hout
  have houtCarried : carried.out = σ.out ++ [d₀, d₁] := by
    simp [carried, κ,
      hrLength.out_eq (by decide),
      hrCoord.out_eq (by decide),
      hrSource.out_eq (by decide),
      hrStart.out_eq (by decide),
      List.append_assoc]
  have hlengthCarried : carried.vars "graph.word.length" =
      graphLength := by
    simpa [carried, κ] using hlengthξ
  have hcondCarried :
      (Cond.lt (.lit 0)
        (.var "graph.word.length")).evalB B carried =
          some true := by
    simpa [hlengthCarried, hpositive] using
      (evalB_condLt
        (evalB_lit (by omega : 0 < B))
        (evalB_var (B := B) (σ := carried) (x := "graph.word.length")
          (by simpa only [hlengthCarried] using hgraphLengthB)))
  have hrBranch : Run B
      (.ite (.lt (.lit 0)
          (.var "graph.word.length"))
        (guardedGraphWordHZAnswerRAM s)
        .skip) carried τ
      (4 + readGraphWordAndCheckCost n +
        acceptedGraphHZBackendCost s G bits + 5) := by
    simpa [Cond.size, Expr.size,
      Nat.add_assoc] using
      (Run.ite_true (d := (.skip : Com))
        hcondCarried hrBackend)
  refine ⟨τ, ?_, ?_⟩
  · let checked := readGraphWordAndCheckCost n
    let accepted := acceptedGraphHZBackendCost s G bits
    have hrun := hrStart.seq (hrSource.seq
      (hrCoord.seq (hrLength.seq
        (hrWriteSource.seq (hrWriteCoord.seq hrBranch)))))
    have hclock : 3 + (1 + (1 + (1 + (2 + (2 + (4 + checked + accepted + 5)))))) =
        14 + checked + accepted + 5 := by omega
    change Run B (dimensionGraphLengthGuardedDecoder s) σ τ
      (3 + (1 + (1 + (1 + (2 + (2 + (4 + checked + accepted + 5))))))) at hrun
    rw [hclock] at hrun
    exact hrun
  · rw [houtBackend, houtCarried]
    simp [dimensionGraphLengthOutputWords,
      List.append_assoc]

end HZDimensionGraphLengthDecoderRAM
end FairDivision.FE.Hardness
