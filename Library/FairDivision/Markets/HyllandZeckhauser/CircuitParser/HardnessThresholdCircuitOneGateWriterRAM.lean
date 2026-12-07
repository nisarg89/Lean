import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleTrace
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleSemantics

/-!
# Exact physical index-array writer for one source gate

The hardwired NEG, NOR, or PURIFY schedule appends exactly its ordered
numeric gadget-edge positions. Its command is selected from the two-bit
gate tag already read from the input.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateScheduleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- A canonical decoded gate record has both exact values and bounded
wire indices; the unused `w` register is initialized below `n` for a
NEG gate. -/
def GateWriterReady {n m : ℕ} (g : Fin m)
    (gate : PureGate n) (σ : Env) : Prop :=
  GateRegisters g gate σ ∧
  BoundedGateRegisters n m g σ

/-- One fixed branch writes exactly the gate's sparse edge-index list. -/
theorem writeGateSchedule_spec
    {n m B : ℕ} (g : Fin m) (gate : PureGate n)
    (σ : Env) (i : ℕ)
    (hB : 4 < B)
    (hN : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) * (n + m * 4) < B)
    (hready : GateWriterReady g gate σ)
    (hcursor : σ.vars "edge.write" = i)
    (hcapacity :
      i + (thresholdGateNumericFormula g gate).length ≤
        (σ.arrs "edge.indices").length)
    (hword :
      i + (thresholdGateNumericFormula g gate).length < B) :
    ∃ τ,
      Run B (writeSchedule (gateSchedule gate)) σ τ
        (scheduleCost (gateSchedule gate)) ∧
      τ.arrs "edge.indices" =
        fillIndexSuffix (σ.arrs "edge.indices") i
          (thresholdGateNumericFormula g gate) ∧
      τ.vars "edge.write" =
        i + (thresholdGateNumericFormula g gate).length ∧
      GateWriterReady g gate τ ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let P : Env → Prop := GateWriterReady g gate
  have hsize : ∀ ρ, P ρ →
      ρ.vars "graph.size" = n + m * 4 := by
    intro ρ hρ
    exact hρ.2.2.1
  have hmap : ∀ ρ, P ρ →
      (gateSchedule gate).map
        (evalIndex (n + m * 4) ρ) =
          (thresholdGateNumericFormula g gate).map some := by
    intro ρ hρ
    exact eval_gateSchedule_eq_numeric g gate ρ hρ.1
  have hpair : ∀ ρ, P ρ →
      ∀ e ∈ gateSchedule gate,
        EdgePairReady B (n + m * 4) ρ e := by
    intro ρ hρ e he
    exact gateSchedule_pairReady g gate ρ
      hρ.2 hN hB hgraphSquare e he
  have htarget : ∀ e ∈ gateSchedule gate,
      IsGateEndpoint e.2 := by
    intro e he
    exact (gateSchedule_endpoints gate e he).2
  have hframe : ∀ (ρ υ : Env) (e : Expr × Expr)
      (K : ℕ), e ∈ gateSchedule gate → P ρ →
      Run B (CircuitEdgeSetWriteRAM.setAndWriteEdge
        e.1 e.2) ρ υ K → P υ := by
    intro ρ υ e K _ hρ hr
    exact ⟨gateRegisters_afterEdge g gate ρ υ
        e.1 e.2 hρ.1 hr,
      boundedGateRegisters_afterEdge g ρ υ
        e.1 e.2 hρ.2 hr⟩
  exact writeSchedule_run B (n + m * 4)
    (gateSchedule gate)
    (thresholdGateNumericFormula g gate)
    P σ i (by omega) hN hready
    hsize hmap hpair htarget hframe
    hcursor hcapacity hword

/-- The two-level gate-kind branch has a bounded physical run with the
same exact array result as the selected schedule. -/
theorem writeGateIndices_spec
    {n m B : ℕ} (g : Fin m) (gate : PureGate n)
    (σ : Env) (i : ℕ)
    (hB : 4 < B)
    (hN : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) * (n + m * 4) < B)
    (hready : GateWriterReady g gate σ)
    (hcursor : σ.vars "edge.write" = i)
    (hcapacity :
      i + (thresholdGateNumericFormula g gate).length ≤
        (σ.arrs "edge.indices").length)
    (hword :
      i + (thresholdGateNumericFormula g gate).length < B) :
    ∃ τ, Run B writeGateIndices σ τ
        (scheduleCost (gateSchedule gate) + 8) ∧
      τ.arrs "edge.indices" =
        fillIndexSuffix (σ.arrs "edge.indices") i
          (thresholdGateNumericFormula g gate) ∧
      τ.vars "edge.write" =
        i + (thresholdGateNumericFormula g gate).length ∧
      GateWriterReady g gate τ ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, harr, hwrite, hreadyτ, hin, hout⟩ :=
    writeGateSchedule_spec g gate σ i hB hN
      hgraphSquare hready hcursor hcapacity hword
  cases gate with
  | neg u v =>
      have hkind : σ.vars "gate.kind" = 0 := hready.1.2.2.2.1
      have hcond :
          (Cond.eq (.var "gate.kind") (.lit 0)).evalB B σ =
            some true := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (by omega : σ.vars "gate.kind" < B))
            (evalB_lit (by omega : 0 < B)))
      refine ⟨τ, ?_, harr, hwrite, hreadyτ, hin, hout⟩
      · have hcost : 4 + scheduleCost negSchedule ≤ scheduleCost negSchedule + 8 := by omega
        simpa only [writeGateIndices, gateSchedule] using
          (Run.ite_true hcond hr).mono hcost
  | nor u v w =>
      have hkind : σ.vars "gate.kind" = 1 := hready.1.2.2.2.1
      have hfirst :
          (Cond.eq (.var "gate.kind") (.lit 0)).evalB B σ =
            some false := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (by omega : σ.vars "gate.kind" < B))
            (evalB_lit (by omega : 0 < B)))
      have hsecond :
          (Cond.eq (.var "gate.kind") (.lit 1)).evalB B σ =
            some true := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (by omega : σ.vars "gate.kind" < B))
            (evalB_lit (by omega : 1 < B)))
      refine ⟨τ, ?_, harr, hwrite, hreadyτ, hin, hout⟩
      · have hcost : 4 + (4 + scheduleCost norSchedule) ≤ scheduleCost norSchedule + 8 := by omega
        simpa only [writeGateIndices, gateSchedule] using
          (Run.ite_false hfirst (Run.ite_true hsecond hr)).mono hcost
  | purify u v w =>
      have hkind : σ.vars "gate.kind" = 2 := hready.1.2.2.2.1
      have hfirst :
          (Cond.eq (.var "gate.kind") (.lit 0)).evalB B σ =
            some false := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (by omega : σ.vars "gate.kind" < B))
            (evalB_lit (by omega : 0 < B)))
      have hsecond :
          (Cond.eq (.var "gate.kind") (.lit 1)).evalB B σ =
            some false := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (by omega : σ.vars "gate.kind" < B))
            (evalB_lit (by omega : 1 < B)))
      refine ⟨τ, ?_, harr, hwrite, hreadyτ, hin, hout⟩
      · have hcost : 4 + (4 + scheduleCost purifySchedule) ≤ scheduleCost purifySchedule + 8 := by omega
        simpa only [writeGateIndices, gateSchedule] using
          (Run.ite_false hfirst (Run.ite_false hsecond hr)).mono hcost

end CircuitGateScheduleRAM
end FairDivision.FE.Hardness
