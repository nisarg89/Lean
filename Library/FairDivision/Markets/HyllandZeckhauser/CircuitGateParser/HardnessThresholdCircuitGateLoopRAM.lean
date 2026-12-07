import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGatePrefixBounds
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateCostBound
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateReadWriteRAM
import Lax808846Proofs.Reasoning

/-!
# Physical loop over all Pure-Circuit gate records

The loop reads the public gate table once and writes the ordered sparse
edge-index array. A single command handles every wire count and gate
count; those dimensions occur only as input registers. The counted
invariant tracks both the unread bitstream and the already written
array prefix.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitGatePrefix CircuitGateTableLists
open CircuitGateReadWriteRAM CircuitGateCostBound
open CircuitGateScheduleRAM

/-- Current gate cursor, input suffix, and exact sparse-index prefix. -/
def GateLoopInvariant {n m : ℕ}
    (C : PureCircuit n m) (initial : List ℕ)
    (tail : List ℕ) (ρ : Env) : Prop :=
  ρ.vars "gate.g" ≤ m ∧
  ρ.vars "gate.count" = m ∧
  ρ.vars "circuit.n" = n ∧
  ρ.vars "graph.size" = n + m * 4 ∧
  ρ.vars "edge.write" =
    (generatedEdgePrefix C (ρ.vars "gate.g")).length ∧
  ρ.arrs "edge.indices" =
    fillIndexSuffix initial 0
      (generatedEdgePrefix C (ρ.vars "gate.g")) ∧
  ρ.inp = unreadGateWords C (ρ.vars "gate.g") ++ tail

/-- Fixed body: parse and emit one gadget, then advance the gate. -/
def gateLoopBody : Com :=
  .seq readAndWriteGate
    (.assign "gate.g"
      (.add (.var "gate.g") (.lit 1)))

/-- Fixed counted loop, including initialization of the gate cursor. -/
def readAllGateRecords : Com :=
  .seq (.assign "gate.g" (.lit 0))
    (.while (.lt (.var "gate.g") (.var "gate.count"))
      gateLoopBody)

/-- Uniform cost of one read/write/increment gate pass. -/
def gatePassBudget (n : ℕ) : ℕ :=
  102 * Nat.size n + 375

/-- Exact sparse-index array after scanning every canonical gate record. -/
theorem readAllGateRecords_spec
    {n m B : ℕ} (C : PureCircuit n m)
    (initial tail : List ℕ)
    (hB : 4 < B)
    (hmB : m < B)
    (hNB : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) * (n + m * 4) < B)
    (hindexB :
      (thresholdCircuitEdgeIndexList C).length < B)
    (hBinary : ∀ k < n,
      2 ^ (Nat.size k + 1) < B)
    (hSquare : ∀ k < n,
      k * k + k + 1 < B)
    (hinitial : initial.length =
      (thresholdCircuitEdgeIndexList C).length) :
    Spec B
      (fun σ =>
        σ.vars "gate.count" = m ∧
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "edge.write" = 0 ∧
        σ.arrs "edge.indices" = initial ∧
        σ.inp = bitWords
          (pureGateTableBits n m C.gate) ++ tail)
      readAllGateRecords
      (fun σ τ =>
        τ.vars "gate.g" = m ∧
        τ.vars "edge.write" =
          (thresholdCircuitEdgeIndexList C).length ∧
        τ.arrs "edge.indices" =
          fillIndexSuffix initial 0
            (thresholdCircuitEdgeIndexList C) ∧
        τ.inp = tail ∧ τ.out = σ.out)
      ((gatePassBudget n + 4) * m + 6) := by
  let I := GateLoopInvariant C initial tail
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "gate.g" < m)
      gateLoopBody
      (fun ρ θ => I θ ∧
        θ.vars "gate.g" = ρ.vars "gate.g" + 1)
      (gatePassBudget n) := by
    intro ρ ⟨hIρ, hlt⟩
    rcases hIρ with
      ⟨hgateLe, hcount, hn, hsize,
        hcursor, harr, hinp⟩
    let k := ρ.vars "gate.g"
    have hk : k < m := hlt
    let g : Fin m := ⟨k, hk⟩
    let gate := C.gate g
    have hinRecord : ρ.inp =
        bitWords (pureGateBits gate) ++
          (unreadGateWords C (k + 1) ++ tail) := by
      rw [hinp, unreadGateWords_step C k hk]
      rw [List.append_assoc]
    have hcursorGate :
        ρ.vars "edge.write" =
          (generatedEdgePrefix C k).length := hcursor
    have harrayLength :
        (ρ.arrs "edge.indices").length = initial.length := by
      rw [harr, fillIndexSuffix_length]
    have hcapacity :
        (generatedEdgePrefix C k).length +
          (thresholdGateNumericFormula g gate).length ≤
            (ρ.arrs "edge.indices").length := by
      rw [← generatedEdgePrefix_length_step C k hk,
        harrayLength, hinitial]
      exact generatedEdgePrefix_length_le_total C (k + 1)
    have hword :
        (generatedEdgePrefix C k).length +
          (thresholdGateNumericFormula g gate).length < B := by
      rw [← generatedEdgePrefix_length_step C k hk]
      exact lt_of_le_of_lt
        (generatedEdgePrefix_length_le_total C (k + 1))
        hindexB
    obtain ⟨υ, hrGate, harrυ, hcursorυ,
        hinυ, houtυ⟩ :=
      readAndWriteGate_spec g gate
        (unreadGateWords C (k + 1) ++ tail)
        ρ (generatedEdgePrefix C k).length
        hB hNB hgraphSquare hBinary hSquare
        hn hsize rfl hinRecord hcursorGate
        hcapacity hword
    have hkυ : υ.vars "gate.g" = k := by
      rw [hrGate.frame_var "gate.g" (by decide)]
    have hkEval :
        (Expr.var "gate.g").evalB B υ = some k := by
      simpa only [hkυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "gate.g")
          (by simpa only [hkυ] using
            (show k < B by omega)))
    have hone : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    have hnextEval :
        (Expr.add (.var "gate.g") (.lit 1)).evalB B υ =
          some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) hkEval hone
          (by simpa only [Bop.apply_add] using
            (show k + 1 < B by omega)))
    let θ := υ.setVar "gate.g" (k + 1)
    have hrInc : Run B
        (.assign "gate.g"
          (.add (.var "gate.g") (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        (Run.assign hnextEval)
    have hcountθ : θ.vars "gate.count" = m := by
      rw [show θ.vars "gate.count" =
          υ.vars "gate.count" by simp [θ, Env.setVar],
        hrGate.frame_var "gate.count" (by decide)]
      exact hcount
    have hnθ : θ.vars "circuit.n" = n := by
      rw [show θ.vars "circuit.n" =
          υ.vars "circuit.n" by simp [θ, Env.setVar],
        hrGate.frame_var "circuit.n" (by decide)]
      exact hn
    have hsizeθ : θ.vars "graph.size" =
        n + m * 4 := by
      rw [show θ.vars "graph.size" =
          υ.vars "graph.size" by simp [θ, Env.setVar],
        hrGate.frame_var "graph.size" (by decide)]
      exact hsize
    have hcursorθ : θ.vars "edge.write" =
        (generatedEdgePrefix C (k + 1)).length := by
      rw [show θ.vars "edge.write" =
          υ.vars "edge.write" by simp [θ, Env.setVar],
        hcursorυ,
        generatedEdgePrefix_length_step C k hk]
    have harrθ : θ.arrs "edge.indices" =
        fillIndexSuffix initial 0
          (generatedEdgePrefix C (k + 1)) := by
      rw [show θ.arrs "edge.indices" =
          υ.arrs "edge.indices" by simp [θ, Env.setVar],
        harrυ, harr]
      exact (fillIndexSuffix_gateStep C k hk initial).symm
    have hinθ : θ.inp =
        unreadGateWords C (k + 1) ++ tail := by
      simpa [θ, Env.setVar] using hinυ
    have hIθ : I θ := by
      exact ⟨by simp [θ, Env.setVar]; omega,
        hcountθ, hnθ, hsizeθ,
        hcursorθ, harrθ, hinθ⟩
    have hcost := gateLoopBody_cost_le gate
    refine ⟨θ, ?_, hIθ, ?_⟩
    · have hr := hrGate.seq hrInc
      exact (by simpa [gateLoopBody,
        gatePassBudget, Nat.add_assoc] using
          hr.mono hcost)
    · simp [θ, Env.setVar, k]
  have hle : ∀ ρ, I ρ → ρ.vars "gate.g" ≤ m :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "gate.count" = m :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "gate.g" "gate.count" I m
      (gatePassBudget n) hmB hle hcount hstep
  intro σ ⟨hcountσ, hnσ, hsizeσ,
      hwriteσ, harrσ, hinpσ⟩
  have hpre : I (σ.setVar "gate.g" 0) := by
    refine ⟨by simp [Env.setVar], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hnσ
    · simpa [Env.setVar] using hsizeσ
    · simpa [Env.setVar, generatedEdgePrefix]
        using hwriteσ
    · simpa [Env.setVar, generatedEdgePrefix, fillIndexSuffix]
        using harrσ
    · simpa [Env.setVar, unreadGateWords_zero]
        using hinpσ
  obtain ⟨τ, hr, hIτ, hgateτ⟩ := hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, hwriteτ, harrτ, hinτ⟩
  refine ⟨τ, ?_, hgateτ, ?_, ?_, ?_, ?_⟩
  · simpa [readAllGateRecords] using hr
  · simpa [hgateτ, generatedEdgePrefix_finish]
      using hwriteτ
  · simpa [hgateτ, generatedEdgePrefix_finish]
      using harrτ
  · simpa [hgateτ, unreadGateWords_finish]
      using hinτ
  · exact hr.out_eq (by decide)

end CircuitGateLoopRAM
end FairDivision.FE.Hardness
