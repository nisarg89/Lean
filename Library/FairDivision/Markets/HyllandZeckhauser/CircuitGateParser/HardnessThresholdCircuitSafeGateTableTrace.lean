import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateCursorRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTraceIndices
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGatePrefix
import Mathlib.Tactic

/-!
# Semantic trace invariant for arbitrary source gate tables

The counted loop has two kinds of states: a rejected source at the
declared end, or a successful prefix whose decoded gate list and
numeric edge-index trace match the physical input suffix and array.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateTableTrace

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitGateListParser
open CircuitGateTraceIndices
open CircuitSafeGateTableProgram
open CircuitGatePrefix CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- Exact prefix relation for the total physical gate-table loop. -/
def SafeGateTableTraceState
    (n m B cap : ℕ)
    (source : List Bool)
    (initial : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "gate.g" ≤ m ∧
  ρ.vars "gate.count" = m ∧
  ρ.vars "circuit.n" = n ∧
  ρ.vars "graph.size" = n + m * 4 ∧
  7 * m ≤
    (ρ.arrs "edge.indices").length ∧
  ρ.vars "input.remaining" =
    ρ.inp.length ∧
  ρ.vars "input.cap" = cap ∧
  ρ.InpBounded B ∧
  ((ρ.vars "input.valid" = 0 ∧
      ρ.vars "gate.g" = m) ∨
    ∃ gates rest,
      gates.length = ρ.vars "gate.g" ∧
      decodePureGateList n
        (ρ.vars "gate.g") source =
          some (gates, rest) ∧
      ρ.inp = bitWords rest ∧
      ρ.vars "edge.write" =
        (gateTraceIndices n m gates).length ∧
      ρ.arrs "edge.indices" =
        fillIndexSuffix initial 0
          (gateTraceIndices n m gates) ∧
      ρ.vars "input.valid" = 1)

/-- The zero cursor and untouched source word establish the trace
invariant before the first gate read. -/
theorem safeGateTableTrace_initial
    (n m B cap : ℕ)
    (source : List Bool)
    (initial : List ℕ)
    (σ : Env)
    (hcount : σ.vars "gate.count" = m)
    (hn : σ.vars "circuit.n" = n)
    (hsize : σ.vars "graph.size" =
      n + m * 4)
    (harr : σ.arrs "edge.indices" =
      initial)
    (harrLength : 7 * m ≤
      initial.length)
    (hin : σ.inp = bitWords source)
    (hremaining :
      σ.vars "input.remaining" =
        source.length)
    (hcap : σ.vars "input.cap" = cap)
    (hvalid : σ.vars "input.valid" = 1)
    (hcursor : σ.vars "edge.write" = 0)
    (hbounded : σ.InpBounded B) :
    SafeGateTableTraceState n m B cap
      source initial
      (σ.setVar "gate.g" 0) := by
  refine ⟨by simp [Env.setVar],
    by simpa [Env.setVar] using hcount,
    by simpa [Env.setVar] using hn,
    by simpa [Env.setVar] using hsize,
    by simpa [Env.setVar, harr]
      using harrLength,
    ?_,
    by simpa [Env.setVar] using hcap,
    hbounded,
    Or.inr ?_⟩
  · simpa [Env.setVar, hin,
      bitWords] using hremaining
  · refine ⟨[], source,
      by simp [Env.setVar],
      by simp [Env.setVar,
        decodePureGateList],
      by simpa [Env.setVar] using hin,
      ?_, ?_,
      by simpa [Env.setVar]
        using hvalid⟩
    · simpa [Env.setVar,
        gateTraceIndices,
        gateTraceIndicesFrom]
        using hcursor
    · simpa [Env.setVar,
        gateTraceIndices,
        gateTraceIndicesFrom,
        fillIndexSuffix] using harr

/-- After a successfully decoded record, both the list parser and the
numeric gadget trace extend by precisely that gate. -/
theorem safeGateTableTrace_extend
    {n m : ℕ}
    (source rest tail : List Bool)
    (gates : List (PureGate n))
    (gate : PureGate n)
    (hk : gates.length < m)
    (hprefix :
      decodePureGateList n
        gates.length source =
          some (gates, rest))
    (hgate :
      decodePureGatePrefix n rest =
        some (gate, tail)) :
    decodePureGateList n
        (gates.length + 1) source =
          some (gates ++ [gate], tail) ∧
      gateTraceIndices n m
        (gates ++ [gate]) =
          gateTraceIndices n m gates ++
            thresholdGateNumericFormula
              ⟨gates.length, hk⟩ gate := by
  exact ⟨decodePureGateList_succ_from_prefix
      n gates.length source rest tail
      gates gate hprefix hgate,
    gateTraceIndices_append_one
      gates gate hk⟩

end CircuitSafeGateTableTrace
end FairDivision.FE.Hardness
