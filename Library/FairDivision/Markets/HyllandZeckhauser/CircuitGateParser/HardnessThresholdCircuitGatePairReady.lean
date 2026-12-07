import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateEndpointBounded
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeSetWriteRAM

/-!
# Per-edge readiness of the fixed gate schedules

A valid gate record and a graph-square word bound supply every numeric
side condition of the reusable costed edge writer. This lemma isolates
the arithmetic from the later seven-step schedule trace.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateScheduleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The exact bounded values required by `setAndWriteEdge_run`. -/
structure EdgePairData (B N : ℕ)
    (σ : Env) (e : Expr × Expr) where
  source : ℕ
  target : ℕ
  sourceEval : e.1.evalB B σ = some source
  targetEval : e.2.evalB B
    (σ.setVar "edge.source" source) = some target
  sourceLt : source < N
  targetLt : target < N
  productLt : N * source < B
  positionLt : target + N * source < B

abbrev EdgePairReady (B N : ℕ) (σ : Env) (e : Expr × Expr) : Prop :=
  Nonempty (EdgePairData B N σ e)

/-- Every edge in a gate schedule satisfies the source/target and
intermediate-word bounds of the physical writer. -/
theorem gateSchedule_pairReady
    {n m B : ℕ} (g : Fin m) (gate : PureGate n)
    (σ : Env)
    (hregs : BoundedGateRegisters n m g σ)
    (hN : n + m * 4 < B)
    (hB4 : 4 < B)
    (hgraphSquare :
      (n + m * 4) * (n + m * 4) < B)
    (e : Expr × Expr) (he : e ∈ gateSchedule gate) :
    EdgePairReady B (n + m * 4) σ e := by
  obtain ⟨hsupported, htargetSupported⟩ :=
    gateSchedule_endpoints gate e he
  obtain ⟨u, huEval, huN⟩ :=
    evalB_gateEndpoint g σ hregs hN hB4 e.1
      hsupported
  have hregsSource :=
    boundedGateRegisters_setEdgeSource g σ hregs u
  obtain ⟨v, hvEval, hvN⟩ :=
    evalB_gateEndpoint g
      (σ.setVar "edge.source" u)
      hregsSource hN hB4 e.2
      htargetSupported
  have hposition : v + (n + m * 4) * u <
      (n + m * 4) * (n + m * 4) :=
    rowMajor_lt_graphSquare _ u v huN hvN
  have hprod : (n + m * 4) * u < B := by
    omega
  exact ⟨⟨u, v, huEval, hvEval,
    huN, hvN, hprod, by omega⟩⟩

/-- The physical edge writer does not change any gate input register. -/
theorem boundedGateRegisters_afterEdge
    {n m B k : ℕ} (g : Fin m)
    (σ τ : Env) (source target : Expr)
    (hregs : BoundedGateRegisters n m g σ)
    (hr : Run B
      (CircuitEdgeSetWriteRAM.setAndWriteEdge
        source target) σ τ k) :
    BoundedGateRegisters n m g τ := by
  rcases hregs with ⟨hn, hsize, hg, hu, hv, hw⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr.frame_var "circuit.n" (by exact of_decide_eq_true rfl)]
    exact hn
  · rw [hr.frame_var "graph.size" (by exact of_decide_eq_true rfl)]
    exact hsize
  · rw [hr.frame_var "gate.g" (by exact of_decide_eq_true rfl)]
    exact hg
  · rw [hr.frame_var "gate.u" (by exact of_decide_eq_true rfl)]
    exact hu
  · rw [hr.frame_var "gate.v" (by exact of_decide_eq_true rfl)]
    exact hv
  · rw [hr.frame_var "gate.w" (by exact of_decide_eq_true rfl)]
    exact hw

end CircuitGateScheduleRAM
end FairDivision.FE.Hardness
