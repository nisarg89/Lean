import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTableTrace
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateReadWriteTotalRAM
import Mathlib.Tactic

/-!
# One total guarded gate-table iteration

The trace invariant makes the accepted and rejected branches explicit.
A rejected record jumps to the declared end. A successful record
extends both the decoded gate list and the physical sparse-index bank.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateTableStep

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateTableTrace
open CircuitSafeGateTableProgram
open CircuitSafeGateCursorRAM
open CircuitSafeGateReadWriteTotalRAM
open CircuitGateListParser
open CircuitGateTraceIndices
open CircuitGatePrefix CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- One physical gate-table pass decreases the unvisited-gate count,
even when it rejects the current record. -/
theorem safeGateTableTrace_step
    (n m B cap : ℕ)
    (source : List Bool)
    (initial : List ℕ)
    (ρ : Env)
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
    (hI : SafeGateTableTraceState
      n m B cap source initial ρ)
    (hbefore : ρ.vars "gate.g" < m) :
    ∃ θ,
      Run B safeReadWriteGateLoopBody
        ρ θ
        (3000 * (source.length + 1) +
          4100) ∧
      SafeGateTableTraceState
        n m B cap source initial θ ∧
      m - θ.vars "gate.g" <
        m - ρ.vars "gate.g" := by
  rcases hI with
    ⟨hgLe, hcount, hn, hsize,
      harrLength, hremaining,
      hcap, hbounded, hmode⟩
  rcases hmode with hfailed | hprefix
  · rcases hfailed with ⟨_, hfinish⟩
    omega
  · rcases hprefix with
      ⟨gates, rest, hlenGates,
        hparsePrefix, hin,
        hcursor, harr, hvalid⟩
    let k := ρ.vars "gate.g"
    let g : Fin m := ⟨k, hbefore⟩
    let i :=
      (gateTraceIndices n m gates).length
    have hrestLength :
        rest.length + k ≤
          source.length := by
      have h :=
        decodePureGateList_suffix_bound
          n k source gates rest
          hparsePrefix
      omega
    have hrestB :
        rest.length + 1 < B := by
      omega
    have hcursorBound :
        i ≤ 7 * g.val := by
      have h :=
        gateTraceIndices_length_le
          n m gates
      dsimp [i, g]
      omega
    obtain ⟨υ, hrGate, hcapυ,
      hremainingυ, hresultυ,
      hboundedυ, houtυ⟩ :=
      (safeReadAndWriteGate_total
        g B cap i rest hB hnB
        hNB hgraphSquare hcapPos
        hwidth hrestB hindexB
        hcursorBound) ρ
        ⟨hn, hsize, rfl,
          hcursor, harrLength,
          hin,
          by simpa [hin, bitWords]
            using hremaining,
          hcap, hvalid, hbounded⟩
    have hcountυ :
        υ.vars "gate.count" = m := by
      rw [hrGate.frame_var "gate.count"
        (by decide)]
      exact hcount
    have hnυ :
        υ.vars "circuit.n" = n := by
      rw [hrGate.frame_var "circuit.n"
        (by decide)]
      exact hn
    have hsizeυ :
        υ.vars "graph.size" =
          n + m * 4 := by
      rw [hrGate.frame_var "graph.size"
        (by decide)]
      exact hsize
    rcases hresultυ with hbad | hgood
    · rcases hbad with
        ⟨hvalidυ, harrυ,
          hcursorυ⟩
      obtain ⟨θ, hrCursor,
        hgθ, hvalidθ,
        hinθ, houtθ⟩ :=
        advanceOrStopGateCursor_invalid
          B m υ (by omega) hmB
          hcountυ hvalidυ
      have hremainingθ :
          θ.vars "input.remaining" =
            θ.inp.length := by
        rw [hrCursor.frame_var
          "input.remaining" (by decide),
          hremainingυ,
          ← hinθ]
      have hcapθ :
          θ.vars "input.cap" = cap := by
        rw [hrCursor.frame_var
          "input.cap" (by decide)]
        exact hcapυ
      have harrLengthθ :
          7 * m ≤
            (θ.arrs "edge.indices").length := by
        rw [hrCursor.frame_arr
          "edge.indices" (by decide),
          harrυ]
        exact harrLength
      have hIθ :
          SafeGateTableTraceState
            n m B cap source initial θ := by
        exact ⟨by omega,
          by rw [hrCursor.frame_var
              "gate.count" (by decide)];
             exact hcountυ,
          by rw [hrCursor.frame_var
              "circuit.n" (by decide)];
             exact hnυ,
          by rw [hrCursor.frame_var
              "graph.size" (by decide)];
             exact hsizeυ,
          harrLengthθ, hremainingθ,
          hcapθ,
          hrCursor.inpBounded hboundedυ,
          Or.inl ⟨hvalidθ, hgθ⟩⟩
      have hbudget :
          (3000 * (rest.length + 1) +
              4000) + 44 ≤
            3000 * (source.length + 1) +
              4100 := by
        omega
      refine ⟨θ, ?_, hIθ, ?_⟩
      · simpa [safeReadWriteGateLoopBody]
          using
            (hrGate.seq hrCursor).mono
              hbudget
      · rw [hgθ]
        omega
    · rcases hgood with
        ⟨gate, tail, hparseGate,
          hvalidυ, hinυ,
          harrυ, hcursorυ⟩
      have hkυ :
          υ.vars "gate.g" = k := by
        rw [hrGate.frame_var "gate.g"
          (by decide)]
      obtain ⟨θ, hrCursor,
        hgθ, hvalidθ,
        hinθ, houtθ⟩ :=
        advanceOrStopGateCursor_valid
          B k υ (by omega)
          (by omega) hkυ hvalidυ
      have hstepPure :=
        safeGateTableTrace_extend
          source rest tail gates gate
          (by simpa [hlenGates]
            using hbefore)
          (by simpa [hlenGates]
            using hparsePrefix)
          hparseGate
      rcases hstepPure with
        ⟨hparseNext, hindicesNext⟩
      have hltGates : gates.length < m := by rw [hlenGates]; exact hbefore
      have hgEq : g = (⟨gates.length, hltGates⟩ : Fin m) := Fin.ext hlenGates.symm
      have harrayNext :
          θ.arrs "edge.indices" =
            fillIndexSuffix initial 0
              (gateTraceIndices n m
                (gates ++ [gate])) := by
        rw [hrCursor.frame_arr
          "edge.indices" (by decide),
          harrυ, harr,
          hindicesNext]
        simpa only [i, hgEq, Nat.zero_add] using
          (fillIndexSuffix_append
            initial 0
            (gateTraceIndices n m gates)
            (thresholdGateNumericFormula
              g gate)).symm
      have hcursorNext :
          θ.vars "edge.write" =
            (gateTraceIndices n m
              (gates ++ [gate])).length := by
        rw [hrCursor.frame_var
          "edge.write" (by decide),
          hcursorυ, hindicesNext,
          List.length_append]
        simp only [i, hgEq]
      have hremainingθ :
          θ.vars "input.remaining" =
            θ.inp.length := by
        rw [hrCursor.frame_var
          "input.remaining" (by decide),
          hremainingυ,
          ← hinθ]
      have hcapθ :
          θ.vars "input.cap" = cap := by
        rw [hrCursor.frame_var
          "input.cap" (by decide)]
        exact hcapυ
      have harrLengthθ :
          7 * m ≤
            (θ.arrs "edge.indices").length := by
        rw [harrayNext,
          fillIndexSuffix_length]
        simpa only [harr, fillIndexSuffix_length] using harrLength
      have hcountθ :
          θ.vars "gate.count" = m := by
        rw [hrCursor.frame_var
          "gate.count" (by decide)]
        exact hcountυ
      have hnθ :
          θ.vars "circuit.n" = n := by
        rw [hrCursor.frame_var
          "circuit.n" (by decide)]
        exact hnυ
      have hsizeθ :
          θ.vars "graph.size" =
            n + m * 4 := by
        rw [hrCursor.frame_var
          "graph.size" (by decide)]
        exact hsizeυ
      have hIθ :
          SafeGateTableTraceState
            n m B cap source initial θ := by
        refine ⟨by omega, hcountθ,
          hnθ, hsizeθ,
          harrLengthθ, hremainingθ,
          hcapθ,
          hrCursor.inpBounded hboundedυ,
          Or.inr ?_⟩
        refine ⟨gates ++ [gate], tail,
          ?_, ?_, ?_, hcursorNext,
          harrayNext, hvalidθ⟩
        · simp [hgθ, hlenGates, k]
        · simpa [hgθ, hlenGates, k]
            using hparseNext
        · rw [hinθ, hinυ]
      have hbudget :
          (3000 * (rest.length + 1) +
              4000) + 44 ≤
            3000 * (source.length + 1) +
              4100 := by
        omega
      refine ⟨θ, ?_, hIθ, ?_⟩
      · simpa [safeReadWriteGateLoopBody]
          using
            (hrGate.seq hrCursor).mono
              hbudget
      · rw [hgθ]
        omega

end CircuitSafeGateTableStep
end FairDivision.FE.Hardness
