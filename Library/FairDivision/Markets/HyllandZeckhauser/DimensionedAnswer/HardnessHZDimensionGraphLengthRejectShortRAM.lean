import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthPositiveRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWordRejectRAM
import Mathlib.Tactic

/-!
# Short degree-invalid run for the dimension-carrying decoder

The graph-only admissibility guard stops before market or rational-answer
work on degree-invalid graphs. Its actual physical run is quadratic in
the graph word and independent of any market-size bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthDecoderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open HZGraphWordPreprocessorRAM
open HZGuardedGraphBackendRAM
open GraphWordAdmissibilityGuardRAM

/-- The positive delimiter still takes the short graph-guard branch when
the canonical dense graph violates the threshold degree promise. -/
theorem dimensionGraphLength_positive_reject_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (bits : List Bool)
    (hbad : ¬ G.IsAdmissible)
    (d₀ d₁ B : ℕ)
    (hB : 3 < B)
    (hd₀ : d₀ < B) (hd₁ : d₁ < B)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (σ : Env)
    (hinσ : σ.inp =
      (dimensionGraphLengthInputWords G bits d₀ d₁).length ::
        dimensionGraphLengthInputWords G bits d₀ d₁)
    (hboundedσ : σ.InpBounded B)
    (hwGuardσ : GuardWorkspace G σ) :
    ∃ τ, Run B
        (dimensionGraphLengthGuardedDecoder s)
        σ τ
        (14 + readGraphWordAndCheckCost n + 5) ∧
      τ.out = σ.out ++ [d₀, d₁] := by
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
  obtain ⟨τ, hrBackend, houtBackend, _⟩ :=
    guardedGraphWordHZAnswer_reject_run
      s G hbad B bits hbinaryB hGraphB hB
      carried hinCarried hwGuardCarried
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
        5) := by
    simpa [Cond.size, Expr.size,
      Nat.add_assoc] using
      (Run.ite_true (d := (.skip : Com))
        hcondCarried hrBackend)
  refine ⟨τ, ?_, ?_⟩
  · let checked := readGraphWordAndCheckCost n
    have hrun := hrStart.seq (hrSource.seq
      (hrCoord.seq (hrLength.seq
        (hrWriteSource.seq (hrWriteCoord.seq hrBranch)))))
    have hclock : 3 + (1 + (1 + (1 + (2 + (2 + (4 + checked + 5)))))) =
        14 + checked + 5 := by omega
    change Run B (dimensionGraphLengthGuardedDecoder s) σ τ
      (3 + (1 + (1 + (1 + (2 + (2 + (4 + checked + 5))))))) at hrun
    rw [hclock] at hrun
    exact hrun
  · rw [houtBackend, houtCarried]

end HZDimensionGraphLengthDecoderRAM
end FairDivision.FE.Hardness
