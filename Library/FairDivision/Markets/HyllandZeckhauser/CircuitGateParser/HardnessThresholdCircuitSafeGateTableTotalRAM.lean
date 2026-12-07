import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTableStep
import Mathlib.Tactic

/-!
# Total fixed physical gate-table loop

The loop variant is the number of declared gates not yet visited. An
accepted record decreases it by one; a rejected record sets it to
zero. The invariant retains the exact decoded gate list and sparse
index bank on the accepted path. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateTableTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateTableTrace
open CircuitSafeGateTableStep
open CircuitSafeGateTableProgram
open CircuitGateTraceIndices
open CircuitGateListParser
open CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- Total parse/write of the declared number of source gate records.
On successful validity, the physical array is the numeric gadget
trace of the exact public decoded gate list. -/
theorem safeReadWriteGateTable_total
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
    (hinitial : 7 * m ≤
      initial.length) :
    Spec B
      (fun σ =>
        σ.vars "gate.count" = m ∧
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "edge.write" = 0 ∧
        σ.arrs "edge.indices" = initial ∧
        σ.inp = bitWords source ∧
        σ.vars "input.remaining" =
          source.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      safeReadWriteGateTable
      (fun σ τ =>
        τ.vars "gate.g" = m ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ gates rest,
            gates.length = m ∧
            decodePureGateList n m source =
              some (gates, rest) ∧
            τ.inp = bitWords rest ∧
            τ.vars "edge.write" =
              (gateTraceIndices n m
                gates).length ∧
            τ.arrs "edge.indices" =
              fillIndexSuffix initial 0
                (gateTraceIndices n m
                  gates) ∧
            τ.vars "input.valid" = 1) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((3000 * (source.length + 1) +
          4104) * m + 6) := by
  let I : Env → Prop :=
    SafeGateTableTraceState
      n m B cap source initial
  let condition : Cond :=
    .lt (.var "gate.g")
      (.var "gate.count")
  let P :=
    3000 * (source.length + 1) +
      4100
  have hdef : ∀ ρ,
      I ρ →
        ∃ v, condition.evalB B ρ =
          some v := by
    intro ρ hIρ
    have hgateLe := hIρ.1
    have hcount := hIρ.2.1
    have hgateB :
        ρ.vars "gate.g" < B := by
      omega
    refine ⟨decide
        (ρ.vars "gate.g" < m), ?_⟩
    simpa [condition, hcount] using
      (evalB_condLt
        (evalB_var (B := B) (σ := ρ)
          (x := "gate.g") hgateB)
        (evalB_var (B := B) (σ := ρ)
          (x := "gate.count")
          (by simpa only [hcount]
            using hmB)))
  have hstep : ∀ ρ,
      I ρ →
        condition.evalB B ρ =
          some true →
        ∃ θ,
          Run B safeReadWriteGateLoopBody
            ρ θ P ∧
          I θ ∧
          m - θ.vars "gate.g" <
            m - ρ.vars "gate.g" := by
    intro ρ hIρ htrue
    have hgateLe := hIρ.1
    have hcount := hIρ.2.1
    have hgateB :
        ρ.vars "gate.g" < B := by
      omega
    have heval :
        condition.evalB B ρ =
          some (decide
            (ρ.vars "gate.g" < m)) := by
      simpa [condition, hcount] using
        (evalB_condLt
          (evalB_var (B := B) (σ := ρ)
            (x := "gate.g") hgateB)
          (evalB_var (B := B) (σ := ρ)
            (x := "gate.count")
            (by simpa only [hcount]
              using hmB)))
    have hbefore :
        ρ.vars "gate.g" < m := by
      by_contra hnot
      simp [hnot] at heval
      rw [heval] at htrue
      cases htrue
    exact safeGateTableTrace_step
      n m B cap source initial ρ
      hB hnB hmB hNB
      hgraphSquare hcapPos hwidth
      hsourceB hindexB hIρ
      hbefore
  intro σ ⟨hcountσ, hnσ,
    hsizeσ, hcursorσ,
    harrσ, hinσ,
    hremainingσ, hcapσ,
    hvalidσ, hboundedσ⟩
  have hzeroEval :
      (Expr.lit 0).evalB B σ =
        some 0 :=
    evalB_lit (by omega)
  let ρ := σ.setVar "gate.g" 0
  have hrInit : Run B
      (.assign "gate.g" (.lit 0))
      σ ρ 2 := by
    simpa [ρ, Expr.size] using
      (Run.assign hzeroEval)
  have hIρ : I ρ :=
    safeGateTableTrace_initial
      n m B cap source initial σ
      hcountσ hnσ hsizeσ
      harrσ hinitial hinσ
      hremainingσ hcapσ
      hvalidσ hcursorσ
      hboundedσ
  obtain ⟨τ, hrLoop, hIτ,
    hfalse⟩ :=
    Run.while_count I
      (fun ζ => m - ζ.vars "gate.g")
      P hdef hstep hIρ
  have hfinish :
      τ.vars "gate.g" = m := by
    have hgateLe := hIτ.1
    have hcount := hIτ.2.1
    have hgateB :
        τ.vars "gate.g" < B := by
      omega
    have heval :
        condition.evalB B τ =
          some (decide
            (τ.vars "gate.g" < m)) := by
      simpa [condition, hcount] using
        (evalB_condLt
          (evalB_var (B := B) (σ := τ)
            (x := "gate.g") hgateB)
          (evalB_var (B := B) (σ := τ)
            (x := "gate.count")
            (by simpa only [hcount]
              using hmB)))
    by_contra hnot
    have hlt : τ.vars "gate.g" < m := by
      omega
    simp [hlt] at heval
    rw [heval] at hfalse
    cases hfalse
  rcases hIτ with
    ⟨_, _, _, _, _,
      hremainingτ, _,
      hboundedτ, hmodeτ⟩
  refine ⟨τ, ?_, hfinish,
    hremainingτ, ?_,
    hboundedτ, ?_⟩
  · have hbudget :
        2 + ((1 + condition.size + P) *
            (m - ρ.vars "gate.g") +
          1 + condition.size) ≤
          (3000 * (source.length + 1) +
            4104) * m + 6 := by
      simp [condition, P, ρ,
        Env.setVar, Cond.size,
        Expr.size]
      ring_nf
      exact le_rfl
    simpa [safeReadWriteGateTable,
      condition] using
      (hrInit.seq hrLoop).mono
        hbudget
  · rcases hmodeτ with hbad | hgood
    · exact Or.inl hbad.1
    · rcases hgood with
        ⟨gates, rest, hlen,
          hparse, hinτ,
          hcursorτ, harrτ,
          hvalidτ⟩
      exact Or.inr ⟨gates, rest,
        by simpa [hfinish] using hlen,
        by simpa [hfinish] using hparse,
        hinτ, hcursorτ,
        harrτ, hvalidτ⟩
  · exact (hrInit.seq hrLoop).out_eq
      (by decide)

end CircuitSafeGateTableTotalRAM
end FairDivision.FE.Hardness
