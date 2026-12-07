import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTableProgram
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateInputBounds
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateCostBound
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateLoopRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Canonical guarded physical loop over all source gates

The same fixed counted loop handles every source circuit. A genuine
word keeps the validity flag high, consumes every gate record, and
fills the sparse edge-index array in manuscript order. Source staged
without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateLoopCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitGatePrefix CircuitGateTableLists
open CircuitSafeGateReadWriteRAM CircuitSafeGateRecordCanonicalRAM
open CircuitSafeGateTableProgram
open CircuitSafeGateInputBounds
open CircuitSafeGateCostBound
open CircuitGateScheduleRAM

/-- Exact physical prefix and unread source suffix at a successful
gate cursor. -/
def SafeGateLoopInvariant
    {n m B cap : ℕ}
    (C : PureCircuit n m)
    (initial tail : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "gate.g" ≤ m ∧
  ρ.vars "gate.count" = m ∧
  ρ.vars "circuit.n" = n ∧
  ρ.vars "graph.size" = n + m * 4 ∧
  ρ.vars "edge.write" =
    (generatedEdgePrefix C
      (ρ.vars "gate.g")).length ∧
  ρ.arrs "edge.indices" =
    fillIndexSuffix initial 0
      (generatedEdgePrefix C
        (ρ.vars "gate.g")) ∧
  ρ.inp =
    unreadGateWords C
      (ρ.vars "gate.g") ++ tail ∧
  ρ.vars "input.remaining" =
    ρ.inp.length ∧
  ρ.vars "input.cap" = cap ∧
  ρ.vars "input.valid" = 1 ∧
  ρ.InpBounded B

/-- Uniform allowance for one accepted gate and cursor advance. -/
def safeGatePassBudget (n : ℕ) : ℕ :=
  492 * Nat.size n + 1610

/-- The guarded loop has the same exact edge-array result as the
canonical parser/writer loop on a genuine public gate table. -/
theorem safeReadWriteGateTable_canonical
    {n m B : ℕ} (C : PureCircuit n m)
    (L : ℕ) (initial tail : List ℕ)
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
        (pureGateTableBits n m C.gate) ++
          tail).length < B)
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
        σ.vars "edge.write" = 0 ∧
        σ.arrs "edge.indices" = initial ∧
        σ.inp = bitWords
          (pureGateTableBits n m C.gate) ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords
            (pureGateTableBits n m C.gate) ++
              tail).length ∧
        σ.vars "input.cap" =
          4 * (L + 1) ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      safeReadWriteGateTable
      (fun σ τ =>
        τ.vars "gate.g" = m ∧
        τ.vars "edge.write" =
          (thresholdCircuitEdgeIndexList C).length ∧
        τ.arrs "edge.indices" =
          fillIndexSuffix initial 0
            (thresholdCircuitEdgeIndexList C) ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" =
          tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((safeGatePassBudget n + 4) * m + 6) := by
  let cap := 4 * (L + 1)
  let I : Env → Prop :=
    SafeGateLoopInvariant
      (B := B) (cap := cap)
      C initial tail
  have hbinary : ∀ k < n,
      2 ^ (Nat.size k + 1) < B := by
    intro k hk
    exact allWireFields_binaryBound
      n L B hnL hwidth k hk
  have hfit : ∀ k < n,
      CircuitCappedBinaryLoopRAM.AllHeaderPlacesBelowCap
        cap ⟨0, 1, false, false⟩
        (Computability.encodeNat k) := by
    intro k hk
    exact allWireFields_capFit
      n L hnL k hk
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "gate.g" < m)
      safeReadWriteGateLoopBody
      (fun ρ θ => I θ ∧
        θ.vars "gate.g" =
          ρ.vars "gate.g" + 1)
      (safeGatePassBudget n) := by
    intro ρ ⟨hIρ, hlt⟩
    rcases hIρ with
      ⟨hgateLe, hcount, hn,
        hsize, hcursor, harr,
        hinp, hremaining,
        hcap, hvalid, hbounded⟩
    let k := ρ.vars "gate.g"
    have hk : k < m := hlt
    let g : Fin m := ⟨k, hk⟩
    let gate := C.gate g
    have hinRecord :
        ρ.inp =
          bitWords (pureGateBits gate) ++
            (unreadGateWords C
              (k + 1) ++ tail) := by
      rw [hinp, unreadGateWords_step C k hk, List.append_assoc]
    have hremainingRecord :
        ρ.vars "input.remaining" =
          (bitWords (pureGateBits gate) ++
            (unreadGateWords C
              (k + 1) ++ tail)).length := by
      rw [hremaining, hinRecord]
    have hrecordB :
        (bitWords (pureGateBits gate) ++
          (unreadGateWords C
            (k + 1) ++ tail)).length < B := by
      exact unreadGateRecord_length_lt_bound
        C k hk tail hsourceB
    have hcursorGate :
        ρ.vars "edge.write" =
          (generatedEdgePrefix C k).length :=
      hcursor
    have harrayLength :
        (ρ.arrs "edge.indices").length =
          initial.length := by
      rw [harr, fillIndexSuffix_length]
    have hcapacity :
        (generatedEdgePrefix C k).length +
          (thresholdGateNumericFormula
            g gate).length ≤
              (ρ.arrs "edge.indices").length := by
      rw [← generatedEdgePrefix_length_step
        C k hk, harrayLength]
      exact (generatedEdgePrefix_length_le_total
        C (k + 1)).trans hinitial
    have hword :
        (generatedEdgePrefix C k).length +
          (thresholdGateNumericFormula
            g gate).length < B := by
      rw [← generatedEdgePrefix_length_step
        C k hk]
      exact lt_of_le_of_lt
        (generatedEdgePrefix_length_le_total
          C (k + 1)) hindexB
    obtain ⟨υ, hrGate, harrυ,
        hcursorυ, hvalidυ,
        hremainingυ, hinυ, houtυ⟩ :=
      safeReadAndWriteGate_canonical
        g gate
        (unreadGateWords C
          (k + 1) ++ tail)
        ρ (generatedEdgePrefix C k).length
        hB hnB (by simpa [cap] using hcapB)
        hNB hgraphSquare hbinary
        hfit hrecordB hn hsize rfl
        hinRecord hremainingRecord
        hcap hvalid hbounded
        hcursorGate hcapacity hword
    have hkυ : υ.vars "gate.g" = k := by
      rw [hrGate.frame_var "gate.g" (by decide)]
    have hkEval :
        (Expr.var "gate.g").evalB B υ =
          some k := by
      simpa only [hkυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "gate.g")
          (by simpa only [hkυ]
            using (show k < B by omega)))
    have hnextEval :
        (Expr.add (.var "gate.g")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add, Expr.add] using
        (evalB_bin (op := .add) hkEval
          (evalB_lit
            (by omega : 1 < B))
          (by simpa only [Bop.apply_add]
            using
              (show k + 1 < B by omega)))
    let θ := υ.setVar "gate.g" (k + 1)
    have hrInc : Run B
        (.assign "gate.g"
          (.add (.var "gate.g")
            (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        (Run.assign hnextEval)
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
          (evalB_lit
            (by omega : 1 < B)))
    have hrBranch : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.assign "gate.g"
            (.add (.var "gate.g")
              (.lit 1)))
          (.assign "gate.g"
            (.var "gate.count")))
        υ θ 44 :=
      (Run.ite_true
        (d := (.assign "gate.g"
          (.var "gate.count")))
        hcond hrInc).mono (by decide)
    have hcountθ :
        θ.vars "gate.count" = m := by
      rw [show θ.vars "gate.count" =
          υ.vars "gate.count" by
            simp [θ, Env.setVar],
        hrGate.frame_var "gate.count"
          (by decide)]
      exact hcount
    have hnθ :
        θ.vars "circuit.n" = n := by
      rw [show θ.vars "circuit.n" =
          υ.vars "circuit.n" by
            simp [θ, Env.setVar],
        hrGate.frame_var "circuit.n"
          (by decide)]
      exact hn
    have hsizeθ :
        θ.vars "graph.size" =
          n + m * 4 := by
      rw [show θ.vars "graph.size" =
          υ.vars "graph.size" by
            simp [θ, Env.setVar],
        hrGate.frame_var "graph.size"
          (by decide)]
      exact hsize
    have hcursorθ :
        θ.vars "edge.write" =
          (generatedEdgePrefix C
            (k + 1)).length := by
      rw [show θ.vars "edge.write" =
          υ.vars "edge.write" by
            simp [θ, Env.setVar],
        hcursorυ,
        generatedEdgePrefix_length_step
          C k hk]
    have harrθ :
        θ.arrs "edge.indices" =
          fillIndexSuffix initial 0
            (generatedEdgePrefix C
              (k + 1)) := by
      rw [show θ.arrs "edge.indices" =
          υ.arrs "edge.indices" by
            simp [θ, Env.setVar],
        harrυ, harr]
      exact
        (fillIndexSuffix_gateStep
          C k hk initial).symm
    have hinθ :
        θ.inp =
          unreadGateWords C (k + 1) ++
            tail := by
      simpa [θ, Env.setVar] using hinυ
    have hremainingθ :
        θ.vars "input.remaining" =
          θ.inp.length := by
      rw [hinθ]
      simpa [θ, Env.setVar] using hremainingυ
    have hcapθ :
        θ.vars "input.cap" = cap := by
      rw [show θ.vars "input.cap" =
          υ.vars "input.cap" by
            simp [θ, Env.setVar],
        hrGate.frame_var "input.cap"
          (by decide)]
      exact hcap
    have hvalidθ :
        θ.vars "input.valid" = 1 := by
      simpa [θ, Env.setVar] using
        hvalidυ
    have hboundedθ :
        θ.InpBounded B :=
      hrInc.inpBounded
        (hrGate.inpBounded hbounded)
    have hIθ : I θ := by
      exact ⟨by simp [θ, Env.setVar];
                 omega,
        hcountθ, hnθ, hsizeθ,
        hcursorθ, harrθ, hinθ,
        hremainingθ, hcapθ,
        hvalidθ, hboundedθ⟩
    refine ⟨θ, ?_, hIθ, ?_⟩
    · have hcost :=
        safeGatePassCost_le gate
      have hbound :
          safeGateRecordCost gate + 6 +
            scheduleCost
              (gateSchedule gate) +
            68 + 44 ≤
              safeGatePassBudget n := by
        dsimp [safeGatePassBudget]
        omega
      simpa [safeReadWriteGateLoopBody,
        advanceOrStopGateCursor,
        safeGatePassBudget,
        Nat.add_assoc] using
          (hrGate.seq hrBranch).mono
            hbound
    · simp [θ, Env.setVar, k]
  have hle : ∀ ρ, I ρ →
      ρ.vars "gate.g" ≤ m :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "gate.count" = m :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "gate.g" "gate.count" I m
      (safeGatePassBudget n)
      hmB hle hcount hstep
  intro σ ⟨hcountσ, hnσ,
    hsizeσ, hwriteσ,
    harrσ, hinpσ,
    hremainingσ, hcapσ,
    hvalidσ, hboundedσ⟩
  have hpre : I
      (σ.setVar "gate.g" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using
        hcountσ
    · simpa [Env.setVar] using hnσ
    · simpa [Env.setVar] using hsizeσ
    · simpa [Env.setVar,
        generatedEdgePrefix]
        using hwriteσ
    · simpa [Env.setVar, generatedEdgePrefix, fillIndexSuffix] using harrσ
    · simpa [Env.setVar,
        unreadGateWords_zero]
        using hinpσ
    · simpa [Env.setVar,
        hinpσ] using hremainingσ
    · simpa [Env.setVar, cap]
        using hcapσ
    · simpa [Env.setVar] using hvalidσ
    · exact hboundedσ
  obtain ⟨τ, hr, hIτ,
    hgateτ⟩ := hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, hwriteτ,
      harrτ, hinτ,
      hremainingτ, _,
      hvalidτ, hboundedτ⟩
  refine ⟨τ, ?_, hgateτ,
    ?_, ?_, ?_, ?_,
    hvalidτ, hboundedτ,
    ?_⟩
  · simpa [safeReadWriteGateTable]
      using hr
  · simpa [hgateτ,
      generatedEdgePrefix_finish]
      using hwriteτ
  · simpa [hgateτ,
      generatedEdgePrefix_finish]
      using harrτ
  · simpa [hgateτ,
      unreadGateWords_finish]
      using hinτ
  · have hinFinal : τ.inp = tail := by
      simpa [hgateτ,
        unreadGateWords_finish]
        using hinτ
    simpa [hinFinal] using hremainingτ
  · exact hr.out_eq (by decide)

end CircuitSafeGateLoopCanonicalRAM
end FairDivision.FE.Hardness
