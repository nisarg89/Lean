import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedArray
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPathTree

/-!
# Actual PURIFY trees in the tagged expanded circuit

This module connects the finite occurrence-path tree to the concrete gate
array. Each listed path edge is the input of the PURIFY gate indexed by its
occurrence; the dedicated occurrence leaves and terminal sink cover the
total raw-gate copy map. Consequently, the tree and copy-leaf fields of the
future `FanoutCertificate` are discharged by actual gates, with no purity
assumption beyond the semantic theorem's pure-root antecedent.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The PURIFY tree for one old wire, using coded tagged names. -/
def taggedFanoutTree
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (u : Fin n) : PurifyNodeTree C.fanoutClosedWireCount :=
  FanoutPathTree.tree
    (fun slot => wireCode (C.leafTag slot))
    (fun slot => wireCode (C.continuationTag slot))
    (wireCode (C.oldTag u)) (C.occurrenceList u)

/-- Its root is precisely the old wire's coded name. -/
theorem taggedFanoutTree_root
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (u : Fin n) :
    (C.taggedFanoutTree wireCode u).root = wireCode (C.oldTag u) := by
  simp [taggedFanoutTree]

/-- Its leaves are the occurrence copies followed by the dedicated sink. -/
theorem taggedFanoutTree_leaves
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (u : Fin n) :
    (C.taggedFanoutTree wireCode u).leaves =
      (C.occurrenceList u).map
        (fun slot => wireCode (C.leafTag slot)) ++
        [wireCode (C.fanoutSinkTag u)] := by
  simp [taggedFanoutTree, FanoutPathTree.tree_leaves,
    FanoutPath.terminal_map, fanoutSinkTag]

/-- The concrete PURIFY tree has one branch per ordered occurrence
of this old wire. -/
theorem taggedFanoutTree_branchCount
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (u : Fin n) :
    (C.taggedFanoutTree wireCode u).branchCount =
      (C.occurrenceList u).length := by
  simpa [taggedFanoutTree] using
    FanoutPathTree.tree_branchCount
      (fun slot => wireCode (C.leafTag slot))
      (fun slot => wireCode (C.continuationTag slot))
      (wireCode (C.oldTag u)) (C.occurrenceList u)

/-- Summing the actual branch counts gives exactly the input-slot count
used in the gate-array allocation. -/
theorem taggedFanoutTree_total_branchCount
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount) :
    (∑ u : Fin n, (C.taggedFanoutTree wireCode u).branchCount) =
      C.fanoutSlotCount := by
  simp only [C.taggedFanoutTree_branchCount wireCode]
  exact C.occurrenceList_total_length

/-- A coded path edge is exactly the input of its indexed PURIFY gate in
the tagged array. -/
theorem taggedCircuit_fanout_path_edge
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (slot : C.InputSlot)
    (input : Fin C.fanoutClosedWireCount)
    (hedge : (slot, input) ∈
      FanoutPath.edges (wireCode (C.oldTag u))
        (fun s => wireCode (C.continuationTag s))
        (C.occurrenceList u)) :
    ∃ h : Fin C.fanoutClosedGateCount,
      (C.taggedCircuit wireCode gateCode).gate h =
        .purify input (wireCode (C.leafTag slot))
          (wireCode (C.continuationTag slot)) := by
  rw [FanoutPath.edges_map] at hedge
  obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hedge
  obtain ⟨s, tag⟩ := pair
  have hs : s = slot := congrArg Prod.fst heq
  have htag : wireCode tag = input := congrArg Prod.snd heq
  subst s
  have hroute : C.fanoutInputTag slot = tag :=
    C.fanoutInputTag_of_path_edge u slot tag hpair
  have hinput : wireCode (C.fanoutInputTag slot) = input :=
    (congrArg wireCode hroute).trans htag
  refine ⟨gateCode (.inr (.inl slot)), ?_⟩
  simpa [hinput] using
    C.taggedCircuit_fanout_gate wireCode gateCode slot

/-- Each wire's named PURIFY tree is genuinely gated by the concrete
expanded circuit. -/
theorem taggedFanoutTree_gated
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    (C.taggedFanoutTree wireCode u).Gated
      (C.taggedCircuit wireCode gateCode) := by
  apply FanoutPathTree.tree_gated
    (C.taggedCircuit wireCode gateCode)
    (fun slot => wireCode (C.leafTag slot))
    (fun slot => wireCode (C.continuationTag slot))
    (wireCode (C.oldTag u)) (C.occurrenceList u)
  intro slot input hedge
  exact C.taggedCircuit_fanout_path_edge
    wireCode gateCode u slot input hedge

/-- Every value of the total raw input-copy map is a leaf of that raw
wire's actual PURIFY tree, including unused gate arguments. -/
theorem taggedFanoutTree_copy_leaf
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (g : Fin gates) (u : Fin n) :
    wireCode (C.copyTag g u) ∈
      (C.taggedFanoutTree wireCode u).leaves := by
  rw [C.taggedFanoutTree_leaves wireCode u]
  rcases C.copyTag_sink_or_occurrence_leaf g u with hsink |
      ⟨slot, _, hslot, hleaf⟩
  · rw [hsink]
    simp
  · rw [hleaf]
    exact List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨slot, hslot, rfl⟩))

end PureCircuit
end FairDivision.FE.Hardness
