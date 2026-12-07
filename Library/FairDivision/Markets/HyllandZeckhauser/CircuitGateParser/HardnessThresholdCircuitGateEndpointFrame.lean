import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGatePairReady

/-!
# Endpoint evaluation ignores the edge-writer's scratch register

The gadget schedules mention only circuit and gate input registers.
Consequently setting `edge.source` between evaluating the two endpoint
expressions does not change the target value.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateScheduleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The endpoint expression's unbounded value is independent of the
edge writer's internal source register. -/
theorem gateEndpoint_eval_setEdgeSource
    (e : Expr) (σ : Env) (v : ℕ)
    (he : IsGateEndpoint e) :
    e.eval (σ.setVar "edge.source" v) = e.eval σ := by
  rcases he with rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    simp [wire, aux, Expr.eval, Env.setVar]

/-- A bounded ready pair has the expected unbounded row-major value. -/
theorem evalIndex_of_pairReady
    (B N : ℕ) (σ : Env) (e : Expr × Expr)
    (hready : EdgePairReady B N σ e)
    (htarget : IsGateEndpoint e.2) :
    evalIndex N σ e =
      some (hready.some.target + N * hready.some.source) := by
  have hsource :=
    Expr.eval_of_evalB hready.some.sourceEval
  have htargetAfter :=
    Expr.eval_of_evalB hready.some.targetEval
  have htargetBefore : e.2.eval σ =
      some hready.some.target := by
    rw [← gateEndpoint_eval_setEdgeSource
      e.2 σ hready.some.source htarget]
    exact htargetAfter
  simp [evalIndex, hsource, htargetBefore]

/-- The complete gate-register relation is framed by one edge write. -/
theorem gateRegisters_afterEdge
    {n m B k : ℕ} (g : Fin m) (gate : PureGate n)
    (σ τ : Env) (source target : Expr)
    (hregs : GateRegisters g gate σ)
    (hr : Run B
      (CircuitEdgeSetWriteRAM.setAndWriteEdge
        source target) σ τ k) :
    GateRegisters g gate τ := by
  cases gate with
  | neg u v =>
      rcases hregs with ⟨hn, hsize, hg, hkind, hu, hv⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr.frame_var "circuit.n" (by exact of_decide_eq_true rfl)]; exact hn
      · rw [hr.frame_var "graph.size" (by exact of_decide_eq_true rfl)]; exact hsize
      · rw [hr.frame_var "gate.g" (by exact of_decide_eq_true rfl)]; exact hg
      · rw [hr.frame_var "gate.kind" (by exact of_decide_eq_true rfl)]; exact hkind
      · rw [hr.frame_var "gate.u" (by exact of_decide_eq_true rfl)]; exact hu
      · rw [hr.frame_var "gate.v" (by exact of_decide_eq_true rfl)]; exact hv
  | nor u v w =>
      rcases hregs with ⟨hn, hsize, hg, hkind, hu, hv, hw⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr.frame_var "circuit.n" (by exact of_decide_eq_true rfl)]; exact hn
      · rw [hr.frame_var "graph.size" (by exact of_decide_eq_true rfl)]; exact hsize
      · rw [hr.frame_var "gate.g" (by exact of_decide_eq_true rfl)]; exact hg
      · rw [hr.frame_var "gate.kind" (by exact of_decide_eq_true rfl)]; exact hkind
      · rw [hr.frame_var "gate.u" (by exact of_decide_eq_true rfl)]; exact hu
      · rw [hr.frame_var "gate.v" (by exact of_decide_eq_true rfl)]; exact hv
      · rw [hr.frame_var "gate.w" (by exact of_decide_eq_true rfl)]; exact hw
  | purify u v w =>
      rcases hregs with ⟨hn, hsize, hg, hkind, hu, hv, hw⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr.frame_var "circuit.n" (by exact of_decide_eq_true rfl)]; exact hn
      · rw [hr.frame_var "graph.size" (by exact of_decide_eq_true rfl)]; exact hsize
      · rw [hr.frame_var "gate.g" (by exact of_decide_eq_true rfl)]; exact hg
      · rw [hr.frame_var "gate.kind" (by exact of_decide_eq_true rfl)]; exact hkind
      · rw [hr.frame_var "gate.u" (by exact of_decide_eq_true rfl)]; exact hu
      · rw [hr.frame_var "gate.v" (by exact of_decide_eq_true rfl)]; exact hv
      · rw [hr.frame_var "gate.w" (by exact of_decide_eq_true rfl)]; exact hw

end CircuitGateScheduleRAM
end FairDivision.FE.Hardness
