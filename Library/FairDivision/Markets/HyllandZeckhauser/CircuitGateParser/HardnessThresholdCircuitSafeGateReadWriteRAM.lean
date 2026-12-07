import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateCoreRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateReadyRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitOneGateWriterRAM
import Mathlib.Tactic

/-!
# Guarded physical read-and-write pass for one genuine gate

The source reader is total on malformed words and sets the validity
flag there. A genuine record enters the shared normalization and
fixed gadget-edge writer. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateReadWriteRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitCappedBinaryLoopRAM
open CircuitSafeGateRecordProgram
open CircuitSafeGateRecordCanonicalRAM
open CircuitSafeGateReadyRAM
open CircuitGateRecordReadyRAM
open CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- On a canonical source record, the guarded physical command fills
exactly the manuscript gadget positions and consumes exactly one
record. -/
theorem safeReadAndWriteGate_canonical
    {n m B cap : ℕ} (g : Fin m)
    (gate : PureGate n) (tail : List ℕ)
    (σ : Env) (i : ℕ)
    (hB : 4 < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hN : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) *
        (n + m * 4) < B)
    (hBinary : ∀ k < n,
      2 ^ (Nat.size k + 1) < B)
    (hfit : ∀ k < n,
      AllHeaderPlacesBelowCap cap
        ⟨0, 1, false, false⟩
        (Computability.encodeNat k))
    (hinputB :
      (bitWords (pureGateBits gate) ++
        tail).length < B)
    (hn : σ.vars "circuit.n" = n)
    (hsize : σ.vars "graph.size" =
      n + m * 4)
    (hg : σ.vars "gate.g" = g.val)
    (hin : σ.inp =
      bitWords (pureGateBits gate) ++ tail)
    (hremaining :
      σ.vars "input.remaining" =
        (bitWords (pureGateBits gate) ++
          tail).length)
    (hcap : σ.vars "input.cap" = cap)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B)
    (hcursor : σ.vars "edge.write" = i)
    (hcapacity :
      i + (thresholdGateNumericFormula
        g gate).length ≤
        (σ.arrs "edge.indices").length)
    (hword :
      i + (thresholdGateNumericFormula
        g gate).length < B) :
    ∃ τ,
      Run B safeReadAndWriteGate σ τ
        (safeGateRecordCost gate + 6 +
          scheduleCost (gateSchedule gate) + 68) ∧
      τ.arrs "edge.indices" =
        fillIndexSuffix
          (σ.arrs "edge.indices") i
          (thresholdGateNumericFormula
            g gate) ∧
      τ.vars "edge.write" =
        i + (thresholdGateNumericFormula
          g gate).length ∧
      τ.vars "input.valid" = 1 ∧
      τ.vars "input.remaining" =
        tail.length ∧
      τ.inp = tail ∧
      τ.out = σ.out := by
  obtain ⟨υ, hrRead, hregsυ,
    hcapυ, hvalidυ, hinυ,
    hremainingυ, hboundedυ,
    houtυ⟩ :=
    (readSafeGateRecord_canonical g
      gate tail (by omega) hnB
      hcapB hBinary hfit hinputB)
      σ ⟨hn, hsize, hg, hin,
        hremaining, hcap,
        hvalid, hbounded⟩
  obtain ⟨κ, hrNorm, hreadyκ,
    hinκ, houtκ⟩ :=
    normalizeUnusedWire_ready (B := B) g gate
      υ (by omega) hregsυ
  have hcursorυ :
      υ.vars "edge.write" = i := by
    rw [hrRead.frame_var "edge.write"
      (by decide)]
    exact hcursor
  have hcursorκ :
      κ.vars "edge.write" = i := by
    rw [hrNorm.frame_var "edge.write"
      (by decide)]
    exact hcursorυ
  have harrυ :
      υ.arrs "edge.indices" =
        σ.arrs "edge.indices" :=
    hrRead.frame_arr "edge.indices"
      (by decide)
  have harrκ :
      κ.arrs "edge.indices" =
        υ.arrs "edge.indices" :=
    hrNorm.frame_arr "edge.indices"
      (by decide)
  have hcapacityκ :
      i + (thresholdGateNumericFormula
        g gate).length ≤
          (κ.arrs "edge.indices").length := by
    rw [harrκ, harrυ]
    exact hcapacity
  obtain ⟨τ, hrWrite, harrτ,
    hcursorτ, _, hinτ,
    houtτ⟩ :=
    writeGateIndices_spec g gate κ i
      hB hN hgraphSquare
      hreadyκ hcursorκ
      hcapacityκ hword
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
        (.seq normalizeUnusedWire
          writeGateIndices)
        .skip) υ τ
      (6 + scheduleCost
        (gateSchedule gate) + 68) :=
    (Run.ite_true (d := (.skip : Com))
      hcond (hrNorm.seq hrWrite)).mono (by
        change 4 + (6 + (scheduleCost (gateSchedule gate) + 8)) ≤ _
        omega)
  have hvalidκ :
      κ.vars "input.valid" = 1 := by
    rw [hrNorm.frame_var "input.valid"
      (by decide)]
    exact hvalidυ
  have hvalidτ :
      τ.vars "input.valid" = 1 := by
    rw [hrWrite.frame_var "input.valid"
      (by decide)]
    exact hvalidκ
  have hremainingκ :
      κ.vars "input.remaining" =
        tail.length := by
    rw [hrNorm.frame_var "input.remaining"
      (by decide)]
    exact hremainingυ
  have hremainingτ :
      τ.vars "input.remaining" =
        tail.length := by
    rw [hrWrite.frame_var "input.remaining"
      (by decide)]
    exact hremainingκ
  refine ⟨τ, ?_, ?_, hcursorτ,
    hvalidτ, hremainingτ,
    ?_, ?_⟩
  · simpa [safeReadAndWriteGate,
      Nat.add_assoc] using
        hrRead.seq hrBranch
  · rw [harrτ, harrκ, harrυ]
  · exact hinτ.trans (hinκ.trans hinυ)
  · exact houtτ.trans
      (houtκ.trans houtυ)

end CircuitSafeGateReadWriteRAM
end FairDivision.FE.Hardness
