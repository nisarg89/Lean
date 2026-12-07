import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedTrees
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSink

/-!
# Connection of PURIFY fanout sinks to the NOR closure

For each original wire, the terminal PURIFY continuation is a leaf of its
fanout tree and the named input of its dedicated NOR gate. The NOR comb's
terminal is then read by the last closing NOT. These are gate-presence and
tree-incidence facts only; global uniqueness of the consuming port remains
for the tagged-circuit port-bijection proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The dedicated terminal of a wire's PURIFY path is its final leaf,
including when the wire has no input occurrences. -/
theorem fanoutSinkTag_mem_taggedFanoutTree_leaves
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (u : Fin n) :
    wireCode (C.fanoutSinkTag u) ∈
      (C.taggedFanoutTree wireCode u).leaves := by
  rw [C.taggedFanoutTree_leaves wireCode u]
  exact List.mem_append.mpr (Or.inr (by simp))

/-- The same terminal leaf is consumed by the actual NOR gate indexed by
the old wire, and appears in the named NOR sink comb. -/
theorem taggedFanout_sink_nor_connection
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    wireCode (C.fanoutSinkTag u) ∈
        (C.taggedFanoutTree wireCode u).leaves ∧
      wireCode (C.fanoutSinkTag u) ∈
        (C.taggedSinkTree wireCode).leaves ∧
      ∃ h : Fin C.fanoutClosedGateCount,
        (C.taggedCircuit wireCode gateCode).gate h =
          .nor (wireCode (C.sinkNorInputTag u))
            (wireCode (C.fanoutSinkTag u))
            (wireCode (C.sinkNorTag u)) := by
  refine ⟨C.fanoutSinkTag_mem_taggedFanoutTree_leaves wireCode u,
    C.fanoutSinkTag_mem_taggedSinkTree_leaves wireCode u, ?_⟩
  exact ⟨gateCode (.inr (.inr (.inl u))),
    C.taggedCircuit_sink_gate wireCode gateCode u⟩

/-- The NOR accumulator's final wire is read by the actual last NOT gate. -/
theorem taggedSink_closure_not_connection
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    ∃ h : Fin C.fanoutClosedGateCount,
      (C.taggedCircuit wireCode gateCode).gate h =
        .neg (C.taggedSinkTree wireCode).root
          (wireCode (C.cycleTag false)) := by
  refine ⟨gateCode (.inr (.inr (.inr true))), ?_⟩
  simpa [C.taggedSinkTree_root wireCode] using
    C.taggedCircuit_last_not wireCode gateCode

end PureCircuit
end FairDivision.FE.Hardness
