import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitRoutingTags

/-!
# Classes of wires appearing on the two finite paths

The finite path lookup never invents an input wire: every selected input
is the initial root or a preceding continuation. The same applies to the
terminal. These classification lemmas prove disjointness needed for local
gate well-formedness, without any semantic assumption about PURIFY outputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FanoutPath

variable {α V : Type*} [DecidableEq α]

/-- A listed gate's selected path input belongs to the root-and-continuation
class. -/
theorem inputWire_mem_root_or_cont (root : V) (cont : α → V)
    (occ : List α) (hnodup : occ.Nodup)
    (key : α) (hkey : key ∈ occ) :
    inputWire root cont occ key ∈ root :: occ.map cont := by
  have hedge := inputWire_mem_edges root cont occ hnodup key hkey
  have hinput : inputWire root cont occ key ∈
      (edges root cont occ).map Prod.snd :=
    List.mem_map.mpr ⟨(key, inputWire root cont occ key), hedge, rfl⟩
  have hlist : inputWire root cont occ key ∈
      (edges root cont occ).map Prod.snd ++ [terminal root cont occ] :=
    List.mem_append.mpr (Or.inl hinput)
  simpa [edges_inputs_and_terminal] using hlist

/-- The path terminal also belongs to its root-and-continuation class. -/
theorem terminal_mem_root_or_cont (root : V) (cont : α → V)
    (occ : List α) :
    terminal root cont occ ∈ root :: occ.map cont := by
  have hlist : terminal root cont occ ∈
      (edges root cont occ).map Prod.snd ++ [terminal root cont occ] :=
    List.mem_append.mpr (Or.inr (by simp))
  simpa [edges_inputs_and_terminal] using hlist

end FanoutPath

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- An occurrence gate reads its old root or a continuation from that
same old wire's path. -/
theorem fanoutInputTag_mem_class (slot : C.InputSlot) :
    C.fanoutInputTag slot ∈
      C.oldTag (C.slotWire slot) ::
        (C.occurrenceList (C.slotWire slot)).map C.continuationTag := by
  exact FanoutPath.inputWire_mem_root_or_cont
    (C.oldTag (C.slotWire slot)) C.continuationTag
    (C.occurrenceList (C.slotWire slot))
    (C.occurrenceList_nodup (C.slotWire slot)) slot
    ((C.mem_occurrenceList_iff (C.slotWire slot) slot).2 rfl)

/-- The dedicated sink is the old root when there are no occurrences, and
otherwise one of that wire's continuation outputs. -/
theorem fanoutSinkTag_mem_class (u : Fin n) :
    C.fanoutSinkTag u ∈
      C.oldTag u :: (C.occurrenceList u).map C.continuationTag := by
  exact FanoutPath.terminal_mem_root_or_cont
    (C.oldTag u) C.continuationTag (C.occurrenceList u)

/-- A NOR gate's accumulator input is the first NOT output or an earlier
NOR output. -/
theorem sinkNorInputTag_mem_class (u : Fin n) :
    C.sinkNorInputTag u ∈
      C.cycleTag true :: C.sinkOrder.map C.sinkNorTag := by
  exact FanoutPath.inputWire_mem_root_or_cont
    (C.cycleTag true) C.sinkNorTag C.sinkOrder
    C.sinkOrder_nodup u (by simp [sinkOrder])

/-- The final NOT reads the last member of the NOR accumulator class. -/
theorem closureRootTag_mem_class :
    C.closureRootTag ∈
      C.cycleTag true :: C.sinkOrder.map C.sinkNorTag := by
  exact FanoutPath.terminal_mem_root_or_cont
    (C.cycleTag true) C.sinkNorTag C.sinkOrder

/-- A PURIFY gate's path input cannot be its newly allocated leaf. -/
theorem fanoutInputTag_ne_leafTag (slot : C.InputSlot) :
    C.fanoutInputTag slot ≠ C.leafTag slot := by
  rcases List.mem_cons.mp (C.fanoutInputTag_mem_class slot) with h | h
  · rw [h]
    simp [oldTag, leafTag]
  · obtain ⟨other, _, ho⟩ := List.mem_map.mp h
    rw [← ho]
    simp [continuationTag, leafTag]

/-- A path sink has a different tag class from every NOR output. -/
theorem fanoutSinkTag_ne_sinkNorTag (u v : Fin n) :
    C.fanoutSinkTag u ≠ C.sinkNorTag v := by
  rcases List.mem_cons.mp (C.fanoutSinkTag_mem_class u) with h | h
  · rw [h]
    simp [oldTag, sinkNorTag]
  · obtain ⟨slot, _, hs⟩ := List.mem_map.mp h
    rw [← hs]
    simp [continuationTag, sinkNorTag]

/-- The NOR accumulator and fanout sink occupy disjoint tag classes. -/
theorem sinkNorInputTag_ne_fanoutSinkTag (u v : Fin n) :
    C.sinkNorInputTag u ≠ C.fanoutSinkTag v := by
  rcases List.mem_cons.mp (C.sinkNorInputTag_mem_class u) with ha | ha
  · rcases List.mem_cons.mp (C.fanoutSinkTag_mem_class v) with hb | hb
    · rw [ha, hb]
      simp [cycleTag, oldTag]
    · obtain ⟨slot, _, hs⟩ := List.mem_map.mp hb
      rw [ha, ← hs]
      simp [cycleTag, continuationTag]
  · obtain ⟨w, _, hw⟩ := List.mem_map.mp ha
    rcases List.mem_cons.mp (C.fanoutSinkTag_mem_class v) with hb | hb
    · rw [← hw, hb]
      simp [sinkNorTag, oldTag]
    · obtain ⟨slot, _, hs⟩ := List.mem_map.mp hb
      rw [← hw, ← hs]
      simp [sinkNorTag, continuationTag]

/-- The last closing NOT never reads its own output. -/
theorem closureRootTag_ne_cycleTag_false :
    C.closureRootTag ≠ C.cycleTag false := by
  rcases List.mem_cons.mp C.closureRootTag_mem_class with h | h
  · rw [h]
    simp [cycleTag]
  · obtain ⟨u, _, hu⟩ := List.mem_map.mp h
    rw [← hu]
    simp [sinkNorTag, cycleTag]

end PureCircuit
end FairDivision.FE.Hardness
