import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSinkIncidence

/-!
# The consumer of each NOR accumulator output

Each NOR output lies on the one ordered accumulator path. It is read by
one later NOR gate or by the final NOT, exclusively. This is the sink-side
path incidence needed for the tagged circuit's unique-consumer proof.
It does not yet exclude every unrelated gate class.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Every NOR output is read by a later NOR accumulator input or is the
final accumulator read by the last NOT. -/
theorem sinkNorTag_path_consumer (u : Fin n) :
    (∃ v : Fin n, C.sinkNorInputTag v = C.sinkNorTag u) ∨
      C.closureRootTag = C.sinkNorTag u := by
  have hu : u ∈ C.sinkOrder := by simp [sinkOrder]
  have hmember : C.sinkNorTag u ∈
      C.cycleTag true :: C.sinkOrder.map C.sinkNorTag := by
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
  have hpath : C.sinkNorTag u ∈
      (FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder).map
          Prod.snd ++ [C.closureRootTag] := by
    simpa [closureRootTag, FanoutPath.edges_inputs_and_terminal] using hmember
  rcases List.mem_append.mp hpath with hedge | hlast
  · obtain ⟨pair, hpair, hp⟩ := List.mem_map.mp hedge
    obtain ⟨v, input⟩ := pair
    have hinput : input = C.sinkNorTag u := hp
    subst input
    exact Or.inl ⟨v,
      C.sinkNorInputTag_of_path_edge v (C.sinkNorTag u) hpair⟩
  · have heq : C.sinkNorTag u = C.closureRootTag := by
      simpa using hlast
    exact Or.inr heq.symm

/-- One NOR output cannot feed two different later NOR gates. -/
theorem sinkNorTag_nor_consumer_unique
    (u v w : Fin n)
    (hv : C.sinkNorInputTag v = C.sinkNorTag u)
    (hw : C.sinkNorInputTag w = C.sinkNorTag u) :
    v = w := by
  have hvEdge : (v, C.sinkNorInputTag v) ∈
      FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder :=
    FanoutPath.inputWire_mem_edges
      (C.cycleTag true) C.sinkNorTag C.sinkOrder
      C.sinkOrder_nodup v (by simp [sinkOrder])
  have hwEdge : (w, C.sinkNorInputTag w) ∈
      FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder :=
    FanoutPath.inputWire_mem_edges
      (C.cycleTag true) C.sinkNorTag C.sinkOrder
      C.sinkOrder_nodup w (by simp [sinkOrder])
  have hnodup : ((FanoutPath.edges (C.cycleTag true)
      C.sinkNorTag C.sinkOrder).map Prod.snd).Nodup :=
    (List.nodup_append'.mp C.sink_accumulator_tags_nodup).1
  have hpair := List.inj_on_of_nodup_map hnodup
    hvEdge hwEdge (by simpa [hv, hw])
  exact congrArg Prod.fst hpair

/-- A NOR output read by a later NOR gate cannot also be the final
accumulator read by the last NOT. -/
theorem sinkNorTag_nor_consumer_ne_final
    (u v : Fin n) (hv : C.sinkNorInputTag v = C.sinkNorTag u) :
    C.closureRootTag ≠ C.sinkNorTag u := by
  have hvEdge : (v, C.sinkNorInputTag v) ∈
      FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder :=
    FanoutPath.inputWire_mem_edges
      (C.cycleTag true) C.sinkNorTag C.sinkOrder
      C.sinkOrder_nodup v (by simp [sinkOrder])
  have hmember : C.sinkNorTag u ∈
      (FanoutPath.edges (C.cycleTag true)
        C.sinkNorTag C.sinkOrder).map Prod.snd :=
    List.mem_map.mpr ⟨(v, C.sinkNorInputTag v), hvEdge,
      by simpa [hv]⟩
  have hdisjoint :=
    List.disjoint_of_nodup_append C.sink_accumulator_tags_nodup
  intro hlast
  exact hdisjoint hmember (by simp [hlast])

end PureCircuit
end FairDivision.FE.Hardness
