import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCompleteGateCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCompleteDimensionGraphRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitDimensionPrefixEmitRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitPrefixGraphRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitGraphEmitRAM
import Mathlib.Tactic

/-!
# Canonical accepted complete-circuit graph program

A genuine public gate-table word follows the accepted physical path:
parse every record, reject no suffix, mark the used sparse indices,
and emit the exact manuscript threshold-graph word. Source staged
without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCompleteDimensionGraphCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitCompleteGateCanonicalRAM
open CircuitCompleteDimensionGraphRAM
open CircuitDimensionPrefixEmitRAM
open CircuitZeroDimensionEmitRAM
open CircuitPrefixGraphRAM
open CircuitGraphEmitRAM
open CircuitEdgeMarkLoopRAM
open CircuitSafeGateLoopCanonicalRAM
open LiteralBitEmitterRAM

/-- A generous explicit cost of the canonical complete-table graph
pass; the source language and command are independent of the circuit.
-/
def canonicalCompleteDimensionGraphCost
    (n m E : ℕ) : ℕ :=
  2 + (((safeGatePassBudget n + 4) * m +
    6) + 60) +
    1000 *
      (E + (n + m * 4) * (n + m * 4) +
        Nat.size (n + m * 4) + 1) +
    100

/-- Exact accepted run for a complete encoded public gate table. -/
theorem completeGateTableDimensionGraphProgram_canonical
    {n m B : ℕ} (C : PureCircuit n m)
    (L : ℕ) (initial : List ℕ)
    (hB : 4 < B)
    (hmB : m < B)
    (hnB : n < B)
    (hNB : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) * (n + m * 4) < B)
    (hindexB :
      (thresholdCircuitEdgeIndexList C).length < B)
    (hsourceB :
      (bitWords
        (pureGateTableBits n m C.gate)).length < B)
    (hnL : n ≤ 2 * L)
    (hwidth : 16 * (L + 1) ^ 2 < B)
    (hcapB : 4 * (L + 1) < B)
    (hinitial :
      (thresholdCircuitEdgeIndexList C).length ≤
        initial.length) :
    Spec B
      (fun σ =>
        σ.vars "gate.count" = m ∧
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "graph.count" =
          (n + m * 4) * (n + m * 4) ∧
        σ.arrs "edge.indices" = initial ∧
        σ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) *
              (n + m * 4)) 0 ∧
        σ.inp = bitWords
          (pureGateTableBits n m C.gate) ∧
        σ.vars "input.remaining" =
          (bitWords
            (pureGateTableBits n m C.gate)).length ∧
        σ.vars "input.cap" =
          4 * (L + 1) ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      completeGateTableDimensionGraphProgram
      (fun σ τ =>
        τ.vars "input.valid" = 1 ∧
        τ.inp = [] ∧
        τ.out = σ.out ++
          (n :: (n + m * 4) :: 0 ::
            bitWords (thresholdGraphBits
              (thresholdGraphOfPureCircuit C))))
      (canonicalCompleteDimensionGraphCost n m
        (thresholdCircuitEdgeIndexList C).length) := by
  intro σ ⟨hcountσ, hnσ, hsizeσ,
    hgraphCountσ, hindicesσ,
    hgraphσ, hinσ, hremainingσ,
    hcapσ, hvalidσ, hboundedσ⟩
  let ζ := σ.setVar "edge.write" 0
  have hrZero : Run B
      (.assign "edge.write" (.lit 0))
      σ ζ 2 := by
    simpa [ζ, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  have hpreParse :
      ζ.vars "gate.count" = m ∧
      ζ.vars "circuit.n" = n ∧
      ζ.vars "graph.size" = n + m * 4 ∧
      ζ.vars "edge.write" = 0 ∧
      ζ.arrs "edge.indices" = initial ∧
      ζ.inp = bitWords
        (pureGateTableBits n m C.gate) ∧
      ζ.vars "input.remaining" =
        (bitWords
          (pureGateTableBits n m C.gate)).length ∧
      ζ.vars "input.cap" =
        4 * (L + 1) ∧
      ζ.vars "input.valid" = 1 ∧
      ζ.InpBounded B := by
    refine ⟨?_, ?_, ?_, by simp [ζ, Env.setVar], hindicesσ, hinσ, ?_, ?_, ?_, ?_⟩
    · simpa [ζ, Env.setVar] using hcountσ
    · simpa [ζ, Env.setVar] using hnσ
    · simpa [ζ, Env.setVar] using hsizeσ
    · simpa [ζ, Env.setVar] using hremainingσ
    · simpa [ζ, Env.setVar] using hcapσ
    · simpa [ζ, Env.setVar] using hvalidσ
    · exact hrZero.inpBounded hboundedσ
  obtain ⟨υ, hrParse, hvalidυ,
      hinυ, hcursorυ, hprefixυ,
      hboundedυ, houtυ⟩ :=
    (readCompleteGateTable_canonical
      C L initial hB hmB hnB hNB
      hgraphSquare hindexB hsourceB
      hnL hwidth hcapB hinitial)
      ζ hpreParse
  let indices :=
    thresholdCircuitEdgeIndexList C
  have hcond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ =
          some true := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalidυ]
            using (show 1 < B by omega)))
        (evalB_lit (by omega : 1 < B)))
  have hcursorEval :
      (Expr.var "edge.write").evalB B υ =
        some indices.length := by
    simpa only [hcursorυ, indices] using
      (evalB_var (B := B) (σ := υ)
        (x := "edge.write")
        (by simpa only [hcursorυ, indices]
          using hindexB))
  let κ := υ.setVar "edge.count"
    indices.length
  have hrCount : Run B
      (.assign "edge.count"
        (.var "edge.write"))
      υ κ 2 := by
    simpa [κ, Expr.size] using
      Run.assign hcursorEval
  have hgraphκ :
      κ.arrs "graph.edges" =
        List.replicate
          ((n + m * 4) *
            (n + m * 4)) 0 := by
    rw [show κ.arrs "graph.edges" =
        υ.arrs "graph.edges" by
          simp [κ, Env.setVar],
      hrParse.frame_arr "graph.edges"
        (by decide)]
    simpa [ζ, Env.setVar] using
      hgraphσ
  have hmarkerPre :
      κ.vars "edge.count" =
        indices.length ∧
      κ.arrs "edge.indices" =
        υ.arrs "edge.indices" ∧
      κ.arrs "graph.edges" =
        List.replicate
          ((n + m * 4) *
            (n + m * 4)) 0 ∧
      κ.inp = [] := by
    refine ⟨by simp [κ, Env.setVar],
      by simp [κ, Env.setVar],
      hgraphκ, ?_⟩
    simpa [κ, Env.setVar] using hinυ
  obtain ⟨θ, hrMark, hgraphθ,
      hinθ, houtθ⟩ :=
    (markCircuitGraph_prefix_spec
      C (υ.arrs "edge.indices") []
      (by omega) hindexB
      hgraphSquare
      (by simpa [indices, hcursorυ]
        using hprefixυ))
      κ (by simpa [indices] using
        hmarkerPre)
  have hsizeθ :
      θ.vars "graph.size" =
        n + m * 4 := by
    rw [hrMark.frame_var "graph.size"
      (by decide),
      hrCount.frame_var "graph.size"
        (by decide),
      hrParse.frame_var "graph.size"
        (by decide)]
    simpa [ζ, Env.setVar] using
      hsizeσ
  have hgraphCountθ :
      θ.vars "graph.count" =
        (n + m * 4) *
          (n + m * 4) := by
    rw [hrMark.frame_var "graph.count"
      (by decide),
      hrCount.frame_var "graph.count"
        (by decide),
      hrParse.frame_var "graph.count"
        (by decide)]
    simpa [ζ, Env.setVar] using
      hgraphCountσ
  have hnθ : θ.vars "circuit.n" = n := by
    rw [hrMark.frame_var "circuit.n" (by decide),
      hrCount.frame_var "circuit.n" (by decide),
      hrParse.frame_var "circuit.n" (by decide)]
    simpa [ζ, Env.setVar] using hnσ
  obtain ⟨τ, hrEmit, houtτ⟩ :=
    (emitDimensionPrefixGraphWord_spec
      C
      (by omega) hnB hNB hgraphSquare)
      θ ⟨hnθ, hsizeθ, hgraphCountθ,
        hgraphθ⟩
  have hrBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.seq
          (.assign "edge.count"
            (.var "edge.write"))
          (.seq markAllEdges emitDimensionPrefixGraphWord))
        emitZeroDimensions) υ τ
      (1000 *
        (indices.length +
          (n + m * 4) * (n + m * 4) +
          Nat.size (n + m * 4) + 1) +
        100) :=
    (Run.ite_true (d := emitZeroDimensions)
      hcond
      (hrCount.seq
        (hrMark.seq hrEmit))).mono
          (by dsimp [indices]; omega)
  have hr : Run B
      completeGateTableDimensionGraphProgram
      σ τ
      (canonicalCompleteDimensionGraphCost n m
        indices.length) := by
    simpa [completeGateTableDimensionGraphProgram,
      canonicalCompleteDimensionGraphCost,
      indices, Nat.add_assoc]
      using hrZero.seq
        (hrParse.seq hrBranch)
  have hvalidτ :
      τ.vars "input.valid" = 1 := by
    rw [hrEmit.frame_var "input.valid"
        (by decide),
      hrMark.frame_var "input.valid"
        (by decide),
      hrCount.frame_var "input.valid"
        (by decide)]
    exact hvalidυ
  have hinτ : τ.inp = [] := by
    rw [hrEmit.frame_inp (by decide)]
    exact hinθ
  have houtFinal :
      τ.out = σ.out ++
        (n :: (n + m * 4) :: 0 ::
          bitWords (thresholdGraphBits
            (thresholdGraphOfPureCircuit C))) := by
    rw [houtτ, houtθ,
      hrCount.out_eq (by decide),
      houtυ,
      hrZero.out_eq (by decide)]
  exact ⟨τ, hr, hvalidτ,
    hinτ, houtFinal⟩

end CircuitCompleteDimensionGraphCanonicalRAM
end FairDivision.FE.Hardness
