import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitRoutingTags
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitPortEquivalence

/-!
# Every raw gate input reads its own PURIFY leaf

The raw circuit can use one wire in several gates. For each raw gate, we
enumerate its ordered input ports and look up the corresponding dedicated
leaf tag by the old input wire. Local gate well-formedness makes those keys
distinct, so the lookup returns exactly that port's leaf. For wire arguments
not read by the gate, the total copy map defaults to the wire's fanout sink
leaf; this keeps the semantic certificate's all-wire copy premise valid.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Old input wire and dedicated copy leaf for each ordered port of a raw
gate. The list has at most two entries. -/
def gateInputPairs (g : Fin gates) :
    List (Fin n × C.ClosedWireTag) :=
  (List.finRange (C.gate g).inputArity).map fun i =>
    ((C.gate g).inputAt i, C.leafTag ⟨g, i⟩)

/-- Each gate-input port occurs in its own finite list. -/
theorem gateInputPair_mem (g : Fin gates)
    (i : Fin (C.gate g).inputArity) :
    ((C.gate g).inputAt i, C.leafTag ⟨g, i⟩) ∈ C.gateInputPairs g := by
  apply List.mem_map.mpr
  exact ⟨i, by simp, rfl⟩

/-- A locally well-formed raw gate has no duplicate input-wire keys. -/
theorem gateInputPairs_nodupKeys
    (hlocal : ∀ g, (C.gate g).WellFormed) (g : Fin gates) :
    ((C.gateInputPairs g).map Prod.fst).Nodup := by
  simpa [gateInputPairs, List.map_map, Function.comp_def] using
    (List.nodup_finRange (C.gate g).inputArity).map
      (PureGate.inputAt_injective (C.gate g) (hlocal g))

/-- Total copy map used by `PureGate.rewireInputs`. Only actual gate inputs
are semantically relevant; its default is also a PURIFY-tree leaf. -/
def copyTag (g : Fin gates) (u : Fin n) : C.ClosedWireTag :=
  (FanoutPath.lookup u (C.gateInputPairs g)).getD (C.fanoutSinkTag u)

/-- The copy map reads the unique leaf assigned to every actual raw input
port, including both distinct ports of a NOR gate. -/
theorem copyTag_at_input
    (hC : C.ProducerWellFormed) (g : Fin gates)
    (i : Fin (C.gate g).inputArity) :
    C.copyTag g ((C.gate g).inputAt i) = C.leafTag ⟨g, i⟩ := by
  have hlookup := FanoutPath.lookup_eq_some_of_mem_nodupKeys
    ((C.gate g).inputAt i) (C.leafTag ⟨g, i⟩)
    (C.gateInputPairs g) (C.gateInputPairs_nodupKeys hC.1 g)
    (C.gateInputPair_mem g i)
  simp [copyTag, hlookup]

/-- Every value of the total copy map is either this wire's dedicated
sink leaf or a leaf assigned to an actual occurrence of that wire. This is
what the later tree certificate needs for input names not read by a gate. -/
theorem copyTag_sink_or_occurrence_leaf (g : Fin gates) (u : Fin n) :
    C.copyTag g u = C.fanoutSinkTag u ∨
      ∃ slot : C.InputSlot,
        C.slotWire slot = u ∧
        slot ∈ C.occurrenceList u ∧
        C.copyTag g u = C.leafTag slot := by
  cases h : FanoutPath.lookup u (C.gateInputPairs g) with
  | none =>
      exact Or.inl (by simp [copyTag, h])
  | some tag =>
      have hmem : (u, tag) ∈ C.gateInputPairs g :=
        FanoutPath.lookup_some_mem u tag (C.gateInputPairs g) h
      obtain ⟨i, _, heq⟩ := List.mem_map.mp hmem
      have hwire : (C.gate g).inputAt i = u :=
        congrArg Prod.fst heq
      have htag : C.leafTag ⟨g, i⟩ = tag :=
        congrArg Prod.snd heq
      refine Or.inr ⟨⟨g, i⟩, hwire, ?_, ?_⟩
      · exact (C.mem_occurrenceList_iff u ⟨g, i⟩).2 hwire
      · simpa [copyTag, h] using htag.symm

end PureCircuit
end FairDivision.FE.Hardness
