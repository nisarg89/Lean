import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateRecordReadyRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitOneGateWriterRAM

/-!
# One complete physical circuit-gadget gate pass

The fixed gate-record reader consumes the next public record, and the
fixed gadget writer appends its five, six, or seven row-major edge
positions. Neither stage reconstructs a finite graph.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateReadWriteRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitGateRecordRAM CircuitGateRecordReadyRAM CircuitGateScheduleRAM

/-- Fixed body for one gate position. -/
def readAndWriteGate : Com :=
  .seq readGateRecordReady writeGateIndices

/-- Exact one-gate pass from a canonical source record to the numeric
edge-index array. The array capacity may cover all later gates too. -/
theorem readAndWriteGate_spec
    {n m B : ℕ} (g : Fin m) (gate : PureGate n)
    (tail : List ℕ) (σ : Env) (i : ℕ)
    (hB : 4 < B)
    (hN : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) * (n + m * 4) < B)
    (hBinary : ∀ k < n,
      2 ^ (Nat.size k + 1) < B)
    (hSquare : ∀ k < n,
      k * k + k + 1 < B)
    (hn : σ.vars "circuit.n" = n)
    (hsize : σ.vars "graph.size" = n + m * 4)
    (hg : σ.vars "gate.g" = g.val)
    (hinput : σ.inp = bitWords (pureGateBits gate) ++ tail)
    (hcursor : σ.vars "edge.write" = i)
    (hcapacity :
      i + (thresholdGateNumericFormula g gate).length ≤
        (σ.arrs "edge.indices").length)
    (hword :
      i + (thresholdGateNumericFormula g gate).length < B) :
    ∃ τ,
      Run B readAndWriteGate σ τ
        (gateRecordCost gate + 6 +
          scheduleCost (gateSchedule gate) + 8) ∧
      τ.arrs "edge.indices" =
        fillIndexSuffix (σ.arrs "edge.indices") i
          (thresholdGateNumericFormula g gate) ∧
      τ.vars "edge.write" =
        i + (thresholdGateNumericFormula g gate).length ∧
      τ.inp = tail ∧ τ.out = σ.out := by
  obtain ⟨υ, hrRead, hreadyυ, hinυ, houtυ⟩ :=
    (readGateRecordReady_spec g gate tail hB
      hBinary hSquare) σ
      ⟨hn, hsize, hg, hinput⟩
  have hcursorυ : υ.vars "edge.write" = i := by
    rw [hrRead.frame_var "edge.write" (by decide)]
    exact hcursor
  have harrayυ : υ.arrs "edge.indices" =
      σ.arrs "edge.indices" :=
    hrRead.frame_arr "edge.indices" (by decide)
  have hcapacityυ :
      i + (thresholdGateNumericFormula g gate).length ≤
        (υ.arrs "edge.indices").length := by
    rw [harrayυ]
    exact hcapacity
  obtain ⟨τ, hrWrite, harrτ, hcursorτ,
      _, hinτ, houtτ⟩ :=
    writeGateIndices_spec g gate υ i hB hN
      hgraphSquare hreadyυ hcursorυ
      hcapacityυ hword
  refine ⟨τ, ?_, ?_, hcursorτ, ?_, ?_⟩
  · simpa [readAndWriteGate, Nat.add_assoc]
      using hrRead.seq hrWrite
  · rw [harrτ, harrayυ]
  · exact hinτ.trans hinυ
  · exact houtτ.trans houtυ

end CircuitGateReadWriteRAM
end FairDivision.FE.Hardness
