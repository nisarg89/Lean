import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairTwoSentinelScanSpec
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairTwoSentinelReplayRAM
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionPrefixAnswerRAM
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionGuardCodec
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Physical run of the fixed guarded two-sentinel postprocessor

The program scans the source, reads exactly two numeric dimensions and
the fixed guard, scans the graph, and writes the all-word HZ payload.
The two dimensions may equal the numeric sentinel because they are
read before the graph scan. Every actual input from the public finite
symbol producer has the displayed shape.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionPrefixPhysicalRun

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open HZPublicPairDimensionGuardCodec
open HZPublicPairDimensionPrefixPhysicalProgram
open HZPublicPairDimensionPrefixAnswerRAM
open HZPublicPairTwoSentinelScanSpec
open HZPublicPairTwoSentinelReplayRAM

/-- One fixed physical program handles every Boolean source, graph,
and answer segment, with unrestricted numerical dimensions. -/
theorem dimensionPrefixToHZPayload_spec
    (B n N : ℕ)
    (source graph answer : List Bool)
    (hB : 5 < B)
    (hnB : n < B) (hNB : N < B)
    (hLength : source.length + graph.length +
      answer.length + 5 < B) :
    Spec B
      (fun σ =>
        let x := guardedTripleWords source graph answer n N
        σ.inp = x.length :: x ∧
        source.length ≤
          (σ.arrs "segment.source").length ∧
        graph.length ≤
          (σ.arrs "segment.graph").length ∧
        σ.InpBounded B)
      dimensionPrefixToHZPayload
      (fun σ τ =>
        τ.out = σ.out ++
          (n :: N :: graph.length :: bitWords graph ++
            (answer.length :: bitWords answer)) ∧
        τ.inp = [])
      (12 * source.length + 23 * graph.length +
        11 * answer.length + 48) := by
  intro σ ⟨hin, hSourceCap, hGraphCap,
    hBounded⟩
  let x := guardedTripleWords source graph answer n N
  have hxLength : x.length =
      source.length + graph.length +
        answer.length + 5 := by
    simp [x, guardedTripleWords, bitWords,
      List.length_append]
    omega
  obtain ⟨σ₁, hrStart, hin₁,
      htotal₁, _, hbounded₁, _⟩ :=
    (startInput_spec B x (by omega))
      σ ⟨by simpa [x] using hin, hBounded⟩
  have hSourceCap₁ : source.length ≤
      (σ₁.arrs "segment.source").length := by
    rw [hrStart.frame_arr "segment.source"
      (by decide)]
    exact hSourceCap
  have hGraphCap₁ : graph.length ≤
      (σ₁.arrs "segment.graph").length := by
    rw [hrStart.frame_arr "segment.graph"
      (by decide)]
    exact hGraphCap
  have hinSource : σ₁.inp =
      bitWords source ++
        2 :: (n :: N :: 0 :: bitWords graph ++
          2 :: bitWords answer) := by
    simpa only [x, guardedTripleWords,
      List.append_assoc, List.cons_append] using hin₁
  obtain ⟨σ₂, hrSource, hsourceCount,
      _, hin₂, _, hout₂⟩ :=
    (scanSegment_bitWords_spec B
      "segment.source" "segment.source.count"
      (by decide) source
      (n :: N :: 0 :: bitWords graph ++
        2 :: bitWords answer)
      σ₁ (by simpa [bitWords] using
        (show source.length + 2 < B by omega))
      (by simpa [bitWords] using hSourceCap₁)
      hinSource)
  have hGraphCap₂ : graph.length ≤
      (σ₂.arrs "segment.graph").length := by
    rw [hrSource.frame_arr "segment.graph"
      (by decide)]
    exact hGraphCap₁
  have htotal₂ : σ₂.vars "input.remaining" =
      x.length := by
    rw [hrSource.frame_var "input.remaining"
      (by decide)]
    exact htotal₁
  let σ₃ := { σ₂.setVar "circuit.n" n with
    inp := N :: 0 :: bitWords graph ++
      2 :: bitWords answer }
  have hrN : Run B (.read "circuit.n")
      σ₂ σ₃ 1 := by
    simpa [σ₃] using Run.read hin₂
  let σ₄ := { σ₃.setVar "graph.size" N with
    inp := 0 :: bitWords graph ++
      2 :: bitWords answer }
  have hrSize : Run B (.read "graph.size")
      σ₃ σ₄ 1 := by
    have hinput : σ₃.inp =
        N :: 0 :: bitWords graph ++
          2 :: bitWords answer := rfl
    simpa [σ₄] using Run.read hinput
  let σ₅ := { σ₄.setVar "graph.guard" 0 with
    inp := bitWords graph ++ 2 :: bitWords answer }
  have hrGuard : Run B (.read "graph.guard")
      σ₄ σ₅ 1 := by
    have hinput : σ₄.inp =
        0 :: bitWords graph ++
          2 :: bitWords answer := rfl
    simpa [σ₅] using Run.read hinput
  have hn₅ : σ₅.vars "circuit.n" = n := by
    simp [σ₅, σ₄, σ₃, Env.setVar]
  have hN₅ : σ₅.vars "graph.size" = N := by
    simp [σ₅, σ₄, Env.setVar]
  have hsourceCount₅ :
      σ₅.vars "segment.source.count" =
        source.length := by
    simpa [σ₅, σ₄, σ₃, Env.setVar]
      using hsourceCount
  have hGraphCap₅ : graph.length ≤
      (σ₅.arrs "segment.graph").length := by
    simpa [σ₅, σ₄, σ₃, Env.setVar]
      using hGraphCap₂
  have htotal₅ : σ₅.vars "input.remaining" =
      x.length := by
    simpa [σ₅, σ₄, σ₃, Env.setVar]
      using htotal₂
  obtain ⟨σ₆, hrGraph, hgraphCount,
      _, hin₆, hgraphPrefix, hout₆⟩ :=
    (scanSegment_bitWords_spec B
      "segment.graph" "segment.graph.count"
      (by decide) graph (bitWords answer)
      σ₅ (by simpa [bitWords] using
        (show graph.length + 2 < B by omega))
      (by simpa [bitWords] using hGraphCap₅)
      (by rfl))
  have hn₆ : σ₆.vars "circuit.n" = n := by
    rw [hrGraph.frame_var "circuit.n"
      (by decide)]
    exact hn₅
  have hN₆ : σ₆.vars "graph.size" = N := by
    rw [hrGraph.frame_var "graph.size"
      (by decide)]
    exact hN₅
  have hsourceCount₆ :
      σ₆.vars "segment.source.count" =
        source.length := by
    rw [hrGraph.frame_var "segment.source.count"
      (by decide)]
    exact hsourceCount₅
  have htotal₆ : σ₆.vars "input.remaining" =
      x.length := by
    rw [hrGraph.frame_var "input.remaining"
      (by decide)]
    exact htotal₅
  have hvalN : (Expr.var "circuit.n").evalB B σ₆ =
      some n := by
    rw [← hn₆]
    apply evalB_var
    simpa only [hn₆] using hnB
  let σ₇ := { σ₆ with out := σ₆.out ++ [n] }
  have hwN : Run B (.write (.var "circuit.n"))
      σ₆ σ₇ 2 := by
    simpa [σ₇, Expr.size] using Run.write hvalN
  have hN₇ : σ₇.vars "graph.size" = N := hN₆
  have hvalSize :
      (Expr.var "graph.size").evalB B σ₇ =
        some N := by
    rw [← hN₇]
    apply evalB_var
    simpa only [hN₇] using hNB
  let σ₈ := { σ₇ with out := σ₇.out ++ [N] }
  have hwSize : Run B (.write (.var "graph.size"))
      σ₇ σ₈ 2 := by
    simpa [σ₈, Expr.size] using Run.write hvalSize
  have hcount₈ :
      σ₈.vars "segment.graph.count" = graph.length := hgraphCount
  have hvalCount :
      (Expr.var "segment.graph.count").evalB B σ₈ =
        some graph.length := by
    rw [← hcount₈]
    apply evalB_var
    rw [hcount₈]
    omega
  let σ₉ := { σ₈ with out :=
    σ₈.out ++ [graph.length] }
  have hwCount : Run B
      (.write (.var "segment.graph.count"))
      σ₈ σ₉ 2 := by
    simpa [σ₉, Expr.size] using
      Run.write hvalCount
  obtain ⟨σ₁₀, hrReplay, houtReplay,
      hinReplay, hcountReplay⟩ :=
    (replayGraph_spec B graph
      (bitWords answer)
      (by omega) (by omega)) σ₉
      ⟨by simpa [σ₉, σ₈, σ₇] using hgraphCount,
        by simpa [σ₉, σ₈, σ₇] using hgraphPrefix,
        by simpa [σ₉, σ₈, σ₇] using hin₆⟩
  have hsourceCount₁₀ :
      σ₁₀.vars "segment.source.count" =
        source.length := by
    rw [hrReplay.frame_var
      "segment.source.count" (by decide)]
    simpa [σ₉, σ₈, σ₇] using hsourceCount₆
  have htotal₁₀ : σ₁₀.vars "input.remaining" =
      x.length := by
    rw [hrReplay.frame_var "input.remaining"
      (by decide)]
    simpa [σ₉, σ₈, σ₇] using htotal₆
  have hanswerPre :
      σ₁₀.vars "input.remaining" =
          source.length + graph.length +
            answer.length + 5 ∧
      σ₁₀.vars "segment.source.count" =
          source.length ∧
      σ₁₀.vars "segment.graph.count" =
          graph.length ∧
      σ₁₀.inp = bitWords answer := by
    exact ⟨by simpa [hxLength] using htotal₁₀,
      hsourceCount₁₀, hcountReplay,
      hinReplay⟩
  obtain ⟨τ, hrAnswer, houtAnswer,
      hinAnswer, _⟩ :=
    (writePrefixedAnswerSuffix_spec B
      source graph answer hB hLength)
      σ₁₀ hanswerPre
  refine ⟨τ, ?_, ?_, hinAnswer⟩
  · have hr := hrStart.seq (hrSource.seq
        (hrN.seq (hrSize.seq (hrGuard.seq
          (hrGraph.seq (hwN.seq (hwSize.seq
            (hwCount.seq (hrReplay.seq
              hrAnswer)))))))))
    have hClock :
        3 + ((12 * source.length + 7) +
          (1 + (1 + (1 + ((12 * graph.length + 7) +
            (2 + (2 + (2 + ((11 * graph.length + 6) +
              (11 * answer.length + 16)))))))))) =
        12 * source.length + 23 * graph.length +
          11 * answer.length + 48 := by omega
    rw [hClock] at hr
    exact hr
  · rw [houtAnswer, houtReplay]
    have hout₁ : σ₁.out = σ.out := hrStart.out_eq (by decide)
    have hout₅ : σ₅.out = σ₂.out := rfl
    simp [σ₉, σ₈, σ₇, hout₆, hout₅,
      hout₂, hout₁, List.append_assoc]

end HZPublicPairDimensionPrefixPhysicalRun
end FairDivision.FE.Hardness
