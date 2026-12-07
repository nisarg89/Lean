import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedGraphTotalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCompleteDimensionGraphRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitDimensionSuffixBound
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitPublicWordBridge
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphCostBound
import Mathlib.Tactic

/-!
# Total public Pure-Circuit graph producer

The fixed physical program reads a source-length word, two guarded
public dimensions, and then the complete gate table. It rejects bad
source data before graph emission. On an accepted source it emits the
exact public threshold graph word. The zeroed array extents below are
logical IMP+ capacities; the compiled RAM starts with zero memory for
all such extents. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitTotalDimensionGraphRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitLengthGuardedGraphTotalRAM
open CircuitLengthGuardedGraphDimensionsRAM
open CircuitCompleteDimensionGraphRAM CircuitZeroDimensionEmitRAM
open CircuitDimensionSuffixBound
open CircuitPublicWordBridge
open CircuitTotalGraphCostBound
open LiteralBitEmitterRAM

/-- Zeroed sparse capacity for the dimensions decoded from a source
word. The rejected-header branch needs no capacity. -/
def initialSparseBank
    (bits : List Bool) : List ℕ :=
  match FairDivision.FE.decodeRationalDimensionsPrefix
    bits with
  | none => []
  | some ((n, m), _) =>
      if n < 16 * (bits.length + 1) ∧
          m < 16 * (bits.length + 1) then
        List.replicate (7 * m) 0
      else []

/-- Zeroed dense graph bank for the same decoded dimensions. -/
def initialDenseBank
    (bits : List Bool) : List ℕ :=
  match FairDivision.FE.decodeRationalDimensionsPrefix
    bits with
  | none => []
  | some ((n, m), _) =>
      if n < 16 * (bits.length + 1) ∧
          m < 16 * (bits.length + 1) then
        List.replicate
          ((n + m * 4) * (n + m * 4)) 0
      else []

/-- One fixed guarded program for every Boolean source word. -/
def totalCircuitDimensionGraphProgram : Com :=
  .seq readLengthGuardedGraphDimensions
    (.ite (.eq (.var "input.valid")
        (.lit 1))
      completeGateTableDimensionGraphProgram
      emitZeroDimensions)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The physical source-to-graph machine rejects or emits precisely
the threshold graph of the public standalone source decoder. -/
theorem totalCircuitDimensionGraphProgram_spec
    (B : ℕ) (bits : List Bool)
    (hB :
      10000 * (bits.length + 1) ^ 2 < B) :
    Spec B
      (fun σ =>
        σ.inp =
          bits.length :: bitWords bits ∧
        σ.arrs "edge.indices" =
          initialSparseBank bits ∧
        σ.arrs "graph.edges" =
          initialDenseBank bits ∧
        σ.InpBounded B)
      totalCircuitDimensionGraphProgram
      (fun σ τ =>
        (τ.vars "input.valid" = 0 ∧
          τ.out = σ.out ++ [0, 0, 0]) ∨
          ∃ (n m : ℕ)
              (C : PureCircuit n m),
            n < 16 * (bits.length + 1) ∧
            m < 16 * (bits.length + 1) ∧
            decodePureCircuitWord bits =
              some (⟨n, m, C⟩ :
                PackedPureCircuit) ∧
            τ.inp = [] ∧
            τ.out = σ.out ++
              (n :: (n + m * 4) :: 0 ::
              bitWords
                (thresholdGraphBits
                  (thresholdGraphOfPureCircuit C))))
      (1000 * (bits.length + 1) +
        1100 +
        10000000 *
          (bits.length + 1) ^ 2 +
        100) := by
  intro σ ⟨hinσ, hindicesσ,
    hgraphσ, hboundedσ⟩
  obtain ⟨υ, hrHeader, hcapυ,
      hremainingυ, hresultυ,
      hboundedυ, houtυ⟩ :=
    (readLengthGuardedGraphDimensions_total
      B bits hB) σ
      ⟨hinσ, hboundedσ⟩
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
              using (show 0 < B by
                nlinarith)))
          (evalB_lit
            (by nlinarith : 1 < B)))
    obtain ⟨θ, hrZeroDimensions, houtZeros, _⟩ :=
      (emitZeroDimensions_spec B (by nlinarith [hB])) υ trivial
    have hbadθ : θ.vars "input.valid" = 0 := by
      rw [hrZeroDimensions.frame_var "input.valid" (by decide)]
      exact hbad
    have hrSkip : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          completeGateTableDimensionGraphProgram
          emitZeroDimensions) υ θ
        (10000000 *
          (bits.length + 1) ^ 2 + 100) :=
      (Run.ite_false hcond
        hrZeroDimensions).mono
          (by simp only [Cond.size, Expr.size]; omega)
    refine ⟨θ, ?_, Or.inl ⟨hbadθ, ?_⟩⟩
    · exact (hrHeader.seq hrSkip).mono (by omega)
    · rw [houtZeros, houtυ]
  · rcases hgood with
      ⟨n, m, tableBits, hDim,
        hvalidυ, hnυ, hmυ,
        hsizeυ, hgraphCountυ,
        hnCap, hmCap, hinυ⟩
    let X := bits.length + 1
    let cap := 4 * X
    have hX : 1 ≤ X := by dsimp [X]; omega
    have hXSq : X ≤ X ^ 2 := by
      simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left X hX
    have hBudget : 10000 * X < B := (Nat.mul_le_mul_left 10000 hXSq).trans_lt hB
    have hcapPos : 0 < cap := by dsimp [cap]; omega
    have hcapWidth : 4 * cap < B := by dsimp [cap]; omega
    have hsourceShort : tableBits.length ≤ bits.length :=
      (Nat.le_add_right tableBits.length 2).trans (dimensionSuffix_length_le bits tableBits n m hDim)
    have hsourceB : tableBits.length + 1 < B := by dsimp [X] at hBudget; omega
    have hnCap' : n < 16 * X := hnCap
    have hmCap' : m < 16 * X := hmCap
    have hnB : n < B := by omega
    have hmB : m < B := by omega
    have hSize : n + m * 4 ≤ 80 * X := by omega
    have hNB : n + m * 4 < B := by omega
    have hgraphSquare : (n + m * 4) * (n + m * 4) < B := by
      calc
        _ ≤ (80 * X) * (80 * X) := Nat.mul_le_mul hSize hSize
        _ = 6400 * X ^ 2 := by ring
        _ ≤ 10000 * X ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ < B := hB
    have hindexB : 7 * m < B := by omega
    have hindicesυ :
        υ.arrs "edge.indices" =
          List.replicate (7 * m) 0 := by
      rw [hrHeader.frame_arr
        "edge.indices" (by decide)]
      simpa [initialSparseBank, hDim, hnCap, hmCap]
        using hindicesσ
    have hgraphυ :
        υ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) *
              (n + m * 4)) 0 := by
      rw [hrHeader.frame_arr
        "graph.edges" (by decide)]
      simpa [initialDenseBank, hDim, hnCap, hmCap]
        using hgraphσ
    have hpre :
        υ.vars "gate.count" = m ∧
        υ.vars "circuit.n" = n ∧
        υ.vars "graph.size" = n + m * 4 ∧
        υ.vars "graph.count" =
          (n + m * 4) * (n + m * 4) ∧
        υ.arrs "edge.indices" =
          List.replicate (7 * m) 0 ∧
        υ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) *
              (n + m * 4)) 0 ∧
        υ.inp = bitWords tableBits ∧
        υ.vars "input.remaining" =
          tableBits.length ∧
        υ.vars "input.cap" = cap ∧
        υ.vars "input.valid" = 1 ∧
        υ.InpBounded B := by
      refine ⟨hmυ, hnυ, hsizeυ,
        hgraphCountυ, hindicesυ,
        hgraphυ, hinυ, ?_, ?_,
        hvalidυ, hboundedυ⟩
      · simpa [hinυ, bitWords]
          using hremainingυ
      · simpa [cap, X]
          using hcapυ
    obtain ⟨θ, hrGraph,
        hresultθ⟩ :=
      (completeGateTableDimensionGraphProgram_total
        n m B cap tableBits
        (List.replicate (7 * m) 0)
        (by omega)
        hnB hmB hNB hgraphSquare
        hcapPos hcapWidth hsourceB
        hindexB (by simp))
        υ hpre
    have hgraphCost :
        completeGraphCost n m
          tableBits.length ≤
            10000000 * X ^ 2 :=
      completeGraphCost_quadratic
        n m bits.length
        tableBits.length
        hnCap hmCap hsourceShort
    have hrGraphBounded : Run B
        completeGateTableDimensionGraphProgram
        υ θ
        (10000000 * X ^ 2) := by
      exact hrGraph.mono
        (by simpa [completeGraphCost]
          using hgraphCost)
    have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some true := by
      simpa [hvalidυ] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hvalidυ]
              using (show 1 < B by
                nlinarith)))
          (evalB_lit
            (by nlinarith : 1 < B)))
    have hrBranch : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          completeGateTableDimensionGraphProgram
          emitZeroDimensions) υ θ
        (10000000 * X ^ 2 + 100) :=
      (Run.ite_true (d := emitZeroDimensions)
        hcond hrGraphBounded).mono
          (by change 4 + 10000000 * X ^ 2 ≤ _; omega)
    have hr : Run B
        totalCircuitDimensionGraphProgram σ θ
        (1000 * (bits.length + 1) +
          1100 +
          10000000 *
            (bits.length + 1) ^ 2 +
          100) := by
      exact (hrHeader.seq hrBranch).mono (by dsimp [X]; omega)
    rcases hresultθ with
      hreject | haccepted
    · exact ⟨θ, hr,
        Or.inl ⟨hreject.1,
          by rw [hreject.2, houtυ]⟩⟩
    · rcases haccepted with
        ⟨C, hTable, hinθ,
          houtθ⟩
      have hCircuit :
          decodePureCircuitWord bits =
            some (⟨n, m, C⟩ :
              PackedPureCircuit) := by
        cases C with
        | mk gate =>
            exact decodePureCircuitWord_of_stages
              bits tableBits n m gate
              hDim hTable
      exact ⟨θ, hr,
        Or.inr ⟨n, m, C,
          hnCap, hmCap, hCircuit, hinθ,
          by rw [houtθ, houtυ]⟩⟩

end CircuitTotalDimensionGraphRAM
end FairDivision.FE.Hardness
