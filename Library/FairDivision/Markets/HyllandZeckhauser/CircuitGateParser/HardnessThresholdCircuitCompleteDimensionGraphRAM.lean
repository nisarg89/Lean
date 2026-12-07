import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCompleteGateTableRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitPrefixGraphRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitZeroDimensionEmitRAM
import Mathlib.Tactic

/-!
# Complete gate-table-to-graph program

The fixed program rejects malformed records and extra source bits.
On an accepted table it counts only the sparse indices actually
written, marks those positions, and serializes the public graph word.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCompleteDimensionGraphRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitCompleteGateTableRAM
open CircuitPrefixGraphRAM
open CircuitDimensionPrefixEmitRAM CircuitZeroDimensionEmitRAM
open CircuitEdgeMarkLoopRAM
open LiteralBitEmitterRAM

/-- Fixed complete source-table graph producer after dimensions have
been parsed and the two memory banks allocated. -/
def completeGateTableDimensionGraphProgram : Com :=
  .seq (.assign "edge.write" (.lit 0))
    (.seq readCompleteGateTable
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.seq
          (.assign "edge.count"
            (.var "edge.write"))
          (.seq markAllEdges emitDimensionPrefixGraphWord))
        emitZeroDimensions))

/-- The gate-table graph producer is total on Boolean source suffixes.
A successful branch emits the public graph word for exactly the
finite circuit decoded by the complete source table. -/
theorem completeGateTableDimensionGraphProgram_total
    (n m B cap : ℕ)
    (source : List Bool)
    (initial : List ℕ)
    (hB : 4 < B)
    (hnB : n < B)
    (hmB : m < B)
    (hNB : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) *
        (n + m * 4) < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hsourceB : source.length + 1 < B)
    (hindexB : 7 * m < B)
    (hinitial : 7 * m ≤ initial.length) :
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
        σ.inp = bitWords source ∧
        σ.vars "input.remaining" =
          source.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      completeGateTableDimensionGraphProgram
      (fun σ τ =>
        (τ.vars "input.valid" = 0 ∧
          τ.out = σ.out ++ [0, 0, 0]) ∨
          ∃ C : PureCircuit n m,
            decodePureGateTable n m source =
              some (C.gate, []) ∧
            τ.inp = [] ∧
            τ.out = σ.out ++
              (n :: (n + m * 4) :: 0 ::
              bitWords (thresholdGraphBits
                (thresholdGraphOfPureCircuit C))))
      (((3000 * (source.length + 1) +
          4104) * m + 6) +
        14 * (7 * m) +
        2 + 1000 *
          ((n + m * 4) * (n + m * 4) +
            Nat.size (n + m * 4) + 1) +
        300) := by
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
  have hpre :
      ζ.vars "gate.count" = m ∧
      ζ.vars "circuit.n" = n ∧
      ζ.vars "graph.size" = n + m * 4 ∧
      ζ.vars "edge.write" = 0 ∧
      ζ.arrs "edge.indices" = initial ∧
      ζ.inp = bitWords source ∧
      ζ.vars "input.remaining" =
        source.length ∧
      ζ.vars "input.cap" = cap ∧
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
  obtain ⟨υ, hrParse, _,
      hresultυ, hboundedυ, houtυ⟩ :=
    (readCompleteGateTable_total
      n m B cap source initial hB hnB hmB
      hNB hgraphSquare hcapPos
      hwidth hsourceB hindexB hinitial)
      ζ hpre
  rcases hresultυ with hbad | hgood
  · have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some false := by
      simpa [hbad] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hbad]
              using (show 0 < B by omega)))
          (evalB_lit (by omega : 1 < B)))
    obtain ⟨τ, hrZeroDimensions, houtZeros, _⟩ :=
      (emitZeroDimensions_spec B (by omega)) υ trivial
    have hbadτ : τ.vars "input.valid" = 0 := by
      rw [hrZeroDimensions.frame_var "input.valid" (by decide)]
      exact hbad
    have hrSkip : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.seq
            (.assign "edge.count"
              (.var "edge.write"))
            (.seq markAllEdges emitDimensionPrefixGraphWord))
          emitZeroDimensions) υ τ 100 :=
      (Run.ite_false hcond
        hrZeroDimensions).mono
          (by decide)
    have hbudget :
        2 +
          ((((3000 * (source.length + 1) +
            4104) * m + 6) + 60) + 100) ≤
          (((3000 * (source.length + 1) +
            4104) * m + 6) +
          14 * (7 * m) +
          2 + 1000 *
            ((n + m * 4) * (n + m * 4) +
              Nat.size (n + m * 4) + 1) +
          300) := by omega
    refine ⟨τ, ?_, Or.inl ⟨hbadτ, ?_⟩⟩
    · simpa [completeGateTableDimensionGraphProgram]
        using (hrZero.seq
          (hrParse.seq hrSkip)).mono hbudget
    · rw [houtZeros, houtυ, hrZero.out_eq (by decide)]
  · rcases hgood with
      ⟨C, htable, hinυ,
        hcursorυ, hprefixυ,
        hvalidυ⟩
    let indices :=
      thresholdCircuitEdgeIndexList C
    have hindexBudget : indices.length ≤ 7 * m := by
      have htrace := CircuitGateTraceIndices.gateTraceIndices_length_le n m (List.ofFn C.gate)
      rw [CircuitGateTraceNumericEquivalence.gateTraceIndices_ofFn_eq_circuit] at htrace
      simpa [indices] using htrace
    have hindexLength : indices.length < B := hindexBudget.trans_lt hindexB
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
          (by simpa only [hcursorυ,
            indices] using hindexLength))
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
      simpa [ζ, Env.setVar] using hgraphσ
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
        (by omega) hindexLength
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
      simpa [ζ, Env.setVar] using hsizeσ
    have hcountθ :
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
        C (by omega) hnB hNB hgraphSquare)
        θ ⟨hnθ, hsizeθ, hcountθ, hgraphθ⟩
    have hrBranch : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.seq
            (.assign "edge.count"
              (.var "edge.write"))
            (.seq markAllEdges emitDimensionPrefixGraphWord))
          emitZeroDimensions) υ τ
        (1000 *
          ((n + m * 4) * (n + m * 4) +
            Nat.size (n + m * 4) + 1) +
          14 * (7 * m) + 200) :=
      (Run.ite_true (d := emitZeroDimensions)
        hcond
        (hrCount.seq
          (hrMark.seq hrEmit))).mono
            (by
              simp only [Cond.size, Expr.size]
              change (thresholdCircuitEdgeIndexList C).length ≤ 7 * m at hindexBudget
              omega)
    have hbudget :
        2 +
          ((((3000 * (source.length + 1) +
            4104) * m + 6) + 60) +
          (1000 *
            ((n + m * 4) * (n + m * 4) +
              Nat.size (n + m * 4) + 1) +
            14 * (7 * m) + 200)) ≤
          (((3000 * (source.length + 1) +
            4104) * m + 6) +
          14 * (7 * m) +
          2 + 1000 *
            ((n + m * 4) * (n + m * 4) +
              Nat.size (n + m * 4) + 1) +
          300) := by omega
    have hr : Run B
        completeGateTableDimensionGraphProgram σ τ
        ((((3000 * (source.length + 1) +
            4104) * m + 6) +
          14 * (7 * m) +
          2 + 1000 *
            ((n + m * 4) * (n + m * 4) +
              Nat.size (n + m * 4) + 1) +
          300)) := by
      simpa [completeGateTableDimensionGraphProgram]
        using (hrZero.seq
          (hrParse.seq hrBranch)).mono
            hbudget
    refine ⟨τ, hr, Or.inr
      ⟨C, htable, ?_, ?_⟩⟩
    · rw [hrEmit.frame_inp (by decide)]
      exact hinθ
    · rw [houtτ, houtθ,
        hrCount.out_eq (by decide),
        houtυ,
        hrZero.out_eq (by decide)]

end CircuitCompleteDimensionGraphRAM
end FairDivision.FE.Hardness
