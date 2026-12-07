import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordTotalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateReadyRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateCoreRAM
import Mathlib.Tactic

/-!
# Total guarded one-gate read/write pass

A rejected record leaves the sparse edge-index array and cursor
untouched. A successful record identifies a finite Pure-Gate and
writes its exact gadget positions. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateReadWriteTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateRecordTotalRAM
open CircuitSafeGateReadWriteRAM
open CircuitSafeGateReadyRAM
open CircuitGateRecordReadyRAM
open CircuitSafeGateCostBound
open CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- One fixed guarded source-record pass is total on Boolean words.
The two outcomes are a silent rejection or an exact one-gate array
extension for the decoded public record. -/
theorem safeReadAndWriteGate_total
    {n m : ℕ} (g : Fin m)
    (B cap i : ℕ) (bits : List Bool)
    (hB : 4 < B)
    (hnB : n < B)
    (hNB : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) *
        (n + m * 4) < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hinputB : bits.length + 1 < B)
    (hindexB : 7 * m < B)
    (hcursorBound : i ≤ 7 * g.val) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "gate.g" = g.val ∧
        σ.vars "edge.write" = i ∧
        7 * m ≤
          (σ.arrs "edge.indices").length ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      safeReadAndWriteGate
      (fun σ τ =>
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∧
          τ.arrs "edge.indices" =
            σ.arrs "edge.indices" ∧
          τ.vars "edge.write" = i ∨
          ∃ gate tail,
            decodePureGatePrefix n bits =
              some (gate, tail) ∧
            τ.vars "input.valid" = 1 ∧
            τ.inp = bitWords tail ∧
            τ.arrs "edge.indices" =
              fillIndexSuffix
                (σ.arrs "edge.indices") i
                (thresholdGateNumericFormula
                  g gate) ∧
            τ.vars "edge.write" =
              i + (thresholdGateNumericFormula
                g gate).length) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (3000 * (bits.length + 1) + 4000) := by
  intro σ ⟨hn, hsize, hg,
    hcursor, harrLength,
    hin, hremaining,
    hcap, hvalid, hbounded⟩
  obtain ⟨υ, hrRead, hnυ,
    hsizeυ, hgυ, hcapυ,
    hremainingυ, hresultυ,
    hboundedυ, houtυ⟩ :=
    (readSafeGateRecord_total_with_frame
      g B cap bits (by omega)
      hnB hcapPos hwidth hinputB)
      σ ⟨hn, hsize, hg,
        hin, hremaining, hcap,
        hvalid, hbounded⟩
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
          (evalB_lit
            (by omega : 1 < B)))
    have hrSkip : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.seq normalizeUnusedWire
            writeGateIndices)
          .skip) υ υ 40 :=
      (Run.ite_false hcond
        (Run.skip (B := B) (σ := υ))).mono
          (by simp [Cond.size, Expr.size])
    have harrυ :
        υ.arrs "edge.indices" =
          σ.arrs "edge.indices" :=
      hrRead.frame_arr "edge.indices"
        (by decide)
    have hcursorυ :
        υ.vars "edge.write" = i := by
      rw [hrRead.frame_var "edge.write"
        (by decide)]
      exact hcursor
    refine ⟨υ, ?_, hcapυ,
      hremainingυ,
      Or.inl ⟨hbad, harrυ,
        hcursorυ⟩,
      hboundedυ, houtυ⟩
    simpa [safeReadAndWriteGate]
      using
        (hrRead.seq hrSkip).mono
          (by omega)
  · rcases hgood with
      ⟨gate, tail, hdecode,
        hvalidυ, hregsυ, hinυ⟩
    obtain ⟨κ, hrNorm,
      hreadyκ, hinκ, houtκ⟩ :=
      normalizeUnusedWire_ready (B := B)
        g gate υ (by omega) hregsυ
    have hlenGate :
        (thresholdGateNumericFormula
          g gate).length ≤ 7 :=
      thresholdGateNumericFormula_length_le_seven
        g gate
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
    have hcapacity :
        i + (thresholdGateNumericFormula
          g gate).length ≤
          (κ.arrs "edge.indices").length := by
      rw [harrκ, harrυ]
      have hgBound := g.isLt
      omega
    have hword :
        i + (thresholdGateNumericFormula
          g gate).length < B := by
      have hgBound := g.isLt
      omega
    obtain ⟨τ, hrWrite,
      harrτ, hcursorτ, _,
      hinτ, houtτ⟩ :=
      writeGateIndices_spec g gate
        κ i hB hNB hgraphSquare
        hreadyκ hcursorκ
        hcapacity hword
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
      (Run.ite_true
        (d := (.skip : Com))
        hcond
        (hrNorm.seq hrWrite)).mono
          (show 1 + (Cond.eq (.var "input.valid") (.lit 1)).size +
              (6 + (scheduleCost (gateSchedule gate) + 8)) ≤
            6 + scheduleCost (gateSchedule gate) + 68 by
              simp [Cond.size, Expr.size] <;> omega)
    have hcapκ :
        κ.vars "input.cap" = cap := by
      rw [hrNorm.frame_var "input.cap"
        (by decide)]
      exact hcapυ
    have hcapτ :
        τ.vars "input.cap" = cap := by
      rw [hrWrite.frame_var "input.cap"
        (by decide)]
      exact hcapκ
    have hremainingκ :
        κ.vars "input.remaining" =
          υ.inp.length := by
      rw [hrNorm.frame_var
        "input.remaining" (by decide)]
      exact hremainingυ
    have hremainingτ :
        τ.vars "input.remaining" =
          τ.inp.length := by
      rw [hrWrite.frame_var
        "input.remaining" (by decide),
        hremainingκ, ← hinκ,
        ← hinτ]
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
    have hbudget :
        (3000 * (bits.length + 1) +
            3000) +
          (6 + scheduleCost
            (gateSchedule gate) + 68) ≤
          3000 * (bits.length + 1) +
            4000 := by
      have hsched :=
        gateSchedule_cost_le gate
      omega
    refine ⟨τ, ?_, hcapτ,
      hremainingτ,
      Or.inr ⟨gate, tail,
        hdecode, hvalidτ,
        ?_, ?_, hcursorτ⟩,
      hrWrite.inpBounded
        (hrNorm.inpBounded hboundedυ),
      ?_⟩
    · simpa [safeReadAndWriteGate]
        using
          (hrRead.seq hrBranch).mono
            hbudget
    · exact hinτ.trans
        (hinκ.trans hinυ)
    · rw [harrτ, harrκ, harrυ]
    · exact houtτ.trans
        (houtκ.trans houtυ)

end CircuitSafeGateReadWriteTotalRAM
end FairDivision.FE.Hardness
