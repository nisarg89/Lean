import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateLoopCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCompleteGateTableRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitPaddedIndexArray
import Mathlib.Tactic

/-!
# Canonical complete gate-table acceptance

The existing manuscript-order gate loop accepts a genuine encoded
table, and the final source-suffix guard sees the empty suffix. The
sparse bank may have more cells than the resulting edge list.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCompleteGateCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateLoopCanonicalRAM
open CircuitCompleteGateTableRAM
open CircuitSafeGateTableProgram
open CircuitPaddedIndexArray
open LiteralBitEmitterRAM

/-- Exact canonical success through the complete table command. -/
theorem readCompleteGateTable_canonical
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
        σ.vars "edge.write" = 0 ∧
        σ.arrs "edge.indices" = initial ∧
        σ.inp = bitWords
          (pureGateTableBits n m C.gate) ∧
        σ.vars "input.remaining" =
          (bitWords
            (pureGateTableBits n m C.gate)).length ∧
        σ.vars "input.cap" =
          4 * (L + 1) ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readCompleteGateTable
      (fun σ τ =>
        τ.vars "input.valid" = 1 ∧
        τ.inp = [] ∧
        τ.vars "edge.write" =
          (thresholdCircuitEdgeIndexList C).length ∧
        (τ.arrs "edge.indices").take
          (τ.vars "edge.write") =
            thresholdCircuitEdgeIndexList C ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (((safeGatePassBudget n + 4) * m +
        6) + 60) := by
  intro σ hσ
  obtain ⟨υ, hrTable, _,
      hcursorυ, hindicesυ,
      hinυ, hremainingυ,
      hvalidυ, hboundedυ,
      houtυ⟩ :=
    (safeReadWriteGateTable_canonical
      C L initial [] hB hmB hnB
      hNB hgraphSquare hindexB
      (by simpa using hsourceB)
      hnL hwidth hcapB hinitial)
      σ (by simpa using hσ)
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
  have hrGuard : Run B
      rejectTrailingSourceBits υ υ 20 :=
    rejectTrailingSourceBits_empty
      B υ (by omega) hremainingυ
  have hrBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        rejectTrailingSourceBits
        .skip) υ υ 60 :=
    (Run.ite_true (d := (.skip : Com))
      hcond hrGuard).mono (by decide)
  have hused :
      (υ.arrs "edge.indices").take
        (υ.vars "edge.write") =
          thresholdCircuitEdgeIndexList C := by
    rw [hcursorυ, hindicesυ]
    exact take_fillIndexSuffix_zero
      initial
      (thresholdCircuitEdgeIndexList C)
      hinitial
  exact ⟨υ,
    by simpa [readCompleteGateTable]
      using hrTable.seq hrBranch,
    hvalidυ, hinυ,
    hcursorυ, hused,
    hboundedυ, houtυ⟩

end CircuitCompleteGateCanonicalRAM
end FairDivision.FE.Hardness
