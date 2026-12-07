import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleRAM

/-!
# Semantic agreement of the fixed gate schedules

The gate parser's registers identify one decoded source gate. Evaluating
its hardwired endpoint schedule yields exactly the arithmetic positions
of that gate's manuscript gadget. This is the data invariant used by
the physical index-array writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateScheduleRAM

open Lax808846Proofs.Imp

/-- The parser's persistent dimensions and current gate record. -/
def GateRegisters {n m : ℕ} (g : Fin m) :
    PureGate n → Env → Prop
  | .neg u v, σ =>
      σ.vars "circuit.n" = n ∧
      σ.vars "graph.size" = n + m * 4 ∧
      σ.vars "gate.g" = g.val ∧
      σ.vars "gate.kind" = 0 ∧
      σ.vars "gate.u" = u.val ∧
      σ.vars "gate.v" = v.val
  | .nor u v w, σ =>
      σ.vars "circuit.n" = n ∧
      σ.vars "graph.size" = n + m * 4 ∧
      σ.vars "gate.g" = g.val ∧
      σ.vars "gate.kind" = 1 ∧
      σ.vars "gate.u" = u.val ∧
      σ.vars "gate.v" = v.val ∧
      σ.vars "gate.w" = w.val
  | .purify u v w, σ =>
      σ.vars "circuit.n" = n ∧
      σ.vars "graph.size" = n + m * 4 ∧
      σ.vars "gate.g" = g.val ∧
      σ.vars "gate.kind" = 2 ∧
      σ.vars "gate.u" = u.val ∧
      σ.vars "gate.v" = v.val ∧
      σ.vars "gate.w" = w.val

/-- The schedule selected for a decoded gate. -/
def gateSchedule {n : ℕ} : PureGate n → List (Expr × Expr)
  | .neg _ _ => negSchedule
  | .nor _ _ _ => norSchedule
  | .purify _ _ _ => purifySchedule

/-- Evaluate one endpoint pair as a row-major position. -/
def evalIndex (N : ℕ) (σ : Env)
    (e : Expr × Expr) : Option ℕ := do
  let source ← e.1.eval σ
  let target ← e.2.eval σ
  pure (target + N * source)

/-- Auxiliary positions are elementary arithmetic in the gate register. -/
theorem eval_aux (n g slot : ℕ) (σ : Env)
    (hn : σ.vars "circuit.n" = n)
    (hg : σ.vars "gate.g" = g) :
    (aux slot).eval σ = some (n + slot + 4 * g) := by
  simp [aux, Expr.eval, Bop.apply, hn, hg] <;> omega

/-- Original wire positions are read without arithmetic. -/
theorem eval_wire (name : String) (σ : Env) :
    (wire name).eval σ = some (σ.vars name) := by
  rfl

/-- The physical schedule evaluates to the exact ordered edge-index
list for every source gate and every gate position. -/
theorem eval_gateSchedule_eq_numeric
    {n m : ℕ} (g : Fin m) (gate : PureGate n)
    (σ : Env) (hregs : GateRegisters g gate σ) :
    (gateSchedule gate).map
      (evalIndex (n + m * 4) σ) =
        (thresholdGateNumericFormula g gate).map some := by
  cases gate with
  | neg u v =>
      rcases hregs with ⟨hn, _, hg, _, hu, hv⟩
      simp [gateSchedule, negSchedule, cycleSchedule,
        thresholdGateNumericFormula,
        thresholdCycleNumericIndices,
        evalIndex, eval_wire, eval_aux,
        Expr.eval, Bop.apply, hn, hg, hu, hv,
        Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]
  | nor u v w =>
      rcases hregs with ⟨hn, _, hg, _, hu, hv, hw⟩
      simp [gateSchedule, norSchedule, cycleSchedule,
        thresholdGateNumericFormula,
        thresholdCycleNumericIndices,
        evalIndex, eval_wire, eval_aux,
        Expr.eval, Bop.apply, hn, hg, hu, hv, hw,
        Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]
  | purify u v w =>
      rcases hregs with ⟨hn, _, hg, _, hu, hv, hw⟩
      simp [gateSchedule, purifySchedule,
        thresholdGateNumericFormula,
        evalIndex, eval_wire, eval_aux,
        Expr.eval, Bop.apply, hn, hg, hu, hv, hw,
        Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]

/-- No hardwired branch emits more than seven sparse graph edges. -/
theorem gateSchedule_length_le_seven
    {n : ℕ} (gate : PureGate n) :
    (gateSchedule gate).length ≤ 7 := by
  cases gate <;>
    simp [gateSchedule, negSchedule, norSchedule,
      purifySchedule, cycleSchedule]

end CircuitGateScheduleRAM
end FairDivision.FE.Hardness
