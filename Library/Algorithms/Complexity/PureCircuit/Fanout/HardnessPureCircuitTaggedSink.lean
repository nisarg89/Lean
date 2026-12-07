import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedArray
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitSinkComb

/-!
# The actual NOR sink path in the tagged expanded circuit

Every original wire contributes one dedicated sink, consumed by one NOR
gate. The NOR outputs form a left accumulator path, starting at the first
closing NOT output and ending at the final closing NOT input. These lemmas
connect that finite path to the concrete gate array; they make no claim
about purity or the values on the closure cycle.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SinkComb

variable {α : Type*} {m gates : ℕ}

/-- One gate per actual accumulator-path edge is exactly the branch premise
required by the named left NOR comb. -/
theorem branchesPresent_of_path_edges
    (C : PureCircuit m gates) (out sink : α → Fin m)
    (acc : NorNodeTree m) (sinks : List α) :
    (∀ a wire,
      (a, wire) ∈ FanoutPath.edges acc.root out sinks →
        ∃ g : Fin gates, C.gate g = .nor wire (sink a) (out a)) →
    BranchesPresent C out sink acc sinks := by
  induction sinks generalizing acc with
  | nil =>
      intro _
      trivial
  | cons a tail ih =>
      intro hgate
      have hhead : ∃ g : Fin gates,
          C.gate g = .nor acc.root (sink a) (out a) :=
        hgate a acc.root (by simp [FanoutPath.edges])
      have htail : ∀ b wire,
          (b, wire) ∈ FanoutPath.edges (out a) out tail →
            ∃ g : Fin gates, C.gate g = .nor wire (sink b) (out b) := by
        intro b wire hmem
        exact hgate b wire (by simp [FanoutPath.edges, hmem])
      refine ⟨hhead, ?_⟩
      exact ih (.branch (out a) acc (.leaf (sink a)))
        (by simpa [NorNodeTree.root] using htail)

end SinkComb

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The concrete NOR path in the coded tagged circuit. -/
def taggedSinkTree
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount) :
    NorNodeTree C.fanoutClosedWireCount :=
  SinkComb.named
    (fun u => wireCode (C.sinkNorTag u))
    (fun u => wireCode (C.fanoutSinkTag u))
    (.leaf (wireCode (C.cycleTag true))) C.sinkOrder

/-- The final NOR accumulator is exactly the input of the last NOT gate. -/
theorem taggedSinkTree_root
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount) :
    (C.taggedSinkTree wireCode).root = wireCode C.closureRootTag := by
  unfold taggedSinkTree
  rw [SinkComb.named_root]
  exact FanoutPath.terminal_map wireCode (C.cycleTag true)
    C.sinkNorTag C.sinkOrder

/-- The sink comb leaves are precisely the first NOT output and one
fanout sink for every old wire. -/
theorem taggedSinkTree_leaves
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount) :
    (C.taggedSinkTree wireCode).leaves =
      [wireCode (C.cycleTag true)] ++
        C.sinkOrder.map (fun u => wireCode (C.fanoutSinkTag u)) := by
  simp [taggedSinkTree, SinkComb.named_leaves, NorNodeTree.leaves]

/-- There is exactly one NOR branch for each original wire. -/
theorem taggedSinkTree_branchCount
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount) :
    (C.taggedSinkTree wireCode).branchCount = n := by
  simp [taggedSinkTree, SinkComb.named_branchCount,
    NorNodeTree.branchCount, sinkOrder]

/-- Each old wire's dedicated fanout sink occurs among the NOR comb's
input leaves. -/
theorem fanoutSinkTag_mem_taggedSinkTree_leaves
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (u : Fin n) :
    wireCode (C.fanoutSinkTag u) ∈
      (C.taggedSinkTree wireCode).leaves := by
  rw [C.taggedSinkTree_leaves wireCode]
  exact List.mem_append.mpr
    (Or.inr (List.mem_map.mpr ⟨u, by simp [sinkOrder], rfl⟩))

/-- A coded sink-path edge is the accumulator input of its concrete NOR
gate in the expanded array. -/
theorem taggedCircuit_sink_path_edge
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) (input : Fin C.fanoutClosedWireCount)
    (hedge : (u, input) ∈
      FanoutPath.edges (wireCode (C.cycleTag true))
        (fun v => wireCode (C.sinkNorTag v)) C.sinkOrder) :
    ∃ h : Fin C.fanoutClosedGateCount,
      (C.taggedCircuit wireCode gateCode).gate h =
        .nor input (wireCode (C.fanoutSinkTag u))
          (wireCode (C.sinkNorTag u)) := by
  rw [FanoutPath.edges_map] at hedge
  obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hedge
  obtain ⟨v, tag⟩ := pair
  have hv : v = u := congrArg Prod.fst heq
  have htag : wireCode tag = input := congrArg Prod.snd heq
  subst v
  have hroute : C.sinkNorInputTag u = tag :=
    C.sinkNorInputTag_of_path_edge u tag hpair
  have hinput : wireCode (C.sinkNorInputTag u) = input :=
    (congrArg wireCode hroute).trans htag
  refine ⟨gateCode (.inr (.inr (.inl u))), ?_⟩
  simpa [hinput] using
    C.taggedCircuit_sink_gate wireCode gateCode u

/-- The named NOR comb is built from actual gates, one per old-wire sink. -/
theorem taggedSinkTree_gated
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    (C.taggedSinkTree wireCode).Gated
      (C.taggedCircuit wireCode gateCode) := by
  let expanded := C.taggedCircuit wireCode gateCode
  let out : Fin n → Fin C.fanoutClosedWireCount :=
    fun u => wireCode (C.sinkNorTag u)
  let sink : Fin n → Fin C.fanoutClosedWireCount :=
    fun u => wireCode (C.fanoutSinkTag u)
  let acc : NorNodeTree C.fanoutClosedWireCount :=
    .leaf (wireCode (C.cycleTag true))
  change (SinkComb.named out sink acc C.sinkOrder).Gated expanded
  apply SinkComb.named_gated expanded out sink acc C.sinkOrder
  · trivial
  · apply SinkComb.branchesPresent_of_path_edges
      expanded out sink acc C.sinkOrder
    intro u input hedge
    exact C.taggedCircuit_sink_path_edge wireCode gateCode u input hedge

end PureCircuit
end FairDivision.FE.Hardness
