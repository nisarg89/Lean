import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitPortIncidence
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSemantics
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOccurrenceOrder

/-!
# Proof obligations for a completed Pure-Circuit fanout compiler

This certificate record states the finite facts that the concrete tagged
gate-array construction must establish. The decoding theorem is already
proved here: any solution of an expanded circuit restricts to a raw solution
using only actual PURIFY-tree gate satisfaction. The same record gives the
exact one-producer/one-consumer `WellFormed` conclusion from unique ports.

Constructing a record from an arbitrary producer-well-formed raw circuit
remains open. Thus this module is a conditional interface, not a hardness
claim or a completed global fanout reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureCircuit

/-- Finite, checkable evidence emitted by the raw-to-restricted compiler. -/
structure FanoutCertificate {n gates m expandedGates : ℕ}
    (raw : PureCircuit n gates)
    (expanded : PureCircuit m expandedGates) where
  wire_count : m = raw.fanoutClosedWireCount
  gate_count : expandedGates = raw.fanoutClosedGateCount
  old : Fin n → Fin m
  copy : Fin gates → Fin n → Fin m
  tree : Fin n → PurifyNodeTree m
  tree_root : ∀ u, (tree u).root = old u
  tree_gated : ∀ u, (tree u).Gated expanded
  copy_leaf : ∀ g u, copy g u ∈ (tree u).leaves
  raw_gate : ∀ g : Fin gates, ∃ h : Fin expandedGates,
    expanded.gate h = (raw.gate g).rewireInputs old (copy g)
  local_wellFormed : ∀ h, (expanded.gate h).WellFormed
  unique_output_port : ∀ v : Fin m,
    ∃! slot : expanded.OutputSlot, expanded.outputSlotWire slot = v
  unique_input_port : ∀ v : Fin m,
    ∃! slot : expanded.InputSlot, expanded.slotWire slot = v

variable {n gates m expandedGates : ℕ}
    {raw : PureCircuit n gates}
    {expanded : PureCircuit m expandedGates}

/-- A completed compiler certificate proves the exact restricted incidence
promise consumed by FE's threshold-gadget bridge. -/
theorem FanoutCertificate.expanded_wellFormed
    (cert : FanoutCertificate raw expanded) : expanded.WellFormed :=
  expanded.wellFormed_of_unique_ports
    cert.local_wellFormed cert.unique_output_port cert.unique_input_port

/-- A completed compiler has the stated linear wire bound. -/
theorem FanoutCertificate.wire_bound
    (cert : FanoutCertificate raw expanded) :
    m ≤ 2 * n + 4 * gates + 2 := by
  rw [cert.wire_count]
  exact raw.fanoutClosedWireCount_le

/-- A completed compiler has the stated linear gate bound. -/
theorem FanoutCertificate.gate_bound
    (cert : FanoutCertificate raw expanded) :
    expandedGates ≤ n + 3 * gates + 2 := by
  rw [cert.gate_count]
  exact raw.fanoutClosedGateCount_le

/-- Every satisfying assignment of the expanded circuit decodes to a
satisfying assignment of the original raw circuit. No unconditional purity
of PURIFY outputs is used. -/
theorem FanoutCertificate.decode_solution
    (cert : FanoutCertificate raw expanded)
    (x : Fin m → PureValue) (hx : expanded.IsSolution x) :
    raw.IsSolution (fun u => x (cert.old u)) := by
  apply raw.decode_solution_of_rewired_gates expanded cert.old cert.copy
    cert.raw_gate x hx
  intro g u hpure
  have hleaf := PurifyNodeTree.leaf_eq_of_pure_root
    expanded x hx (cert.tree u) (cert.tree_gated u)
    (cert.copy g u) (cert.copy_leaf g u)
  rw [cert.tree_root u] at hleaf
  exact hleaf hpure

end PureCircuit
end FairDivision.FE.Hardness
