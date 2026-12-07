import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetOutgoingLocal

/-!
# Transport threshold-gadget neighborhoods through the vertex numbering

The source gadget is easiest to reason about on the tagged vertex type. This
module relates its finite edge filters to the numbered graph used by the
threshold-game source relation. Cardinality preservation is the geometric
input to the admissibility proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

def typedInNeighbors (y : ThresholdGadgetVertex n m) :
    Finset (ThresholdGadgetVertex n m) :=
  Finset.univ.filter (fun x => (x, y) ∈ thresholdGadgetEdges C)

def typedOutNeighbors (x : ThresholdGadgetVertex n m) :
    Finset (ThresholdGadgetVertex n m) :=
  Finset.univ.filter (fun y => (x, y) ∈ thresholdGadgetEdges C)

theorem thresholdTypedInNeighbors_mem_iff
    (x y : ThresholdGadgetVertex n m) :
    x ∈ typedInNeighbors C y ↔ (x, y) ∈ thresholdGadgetEdges C := by
  simp [typedInNeighbors]

theorem thresholdTypedOutNeighbors_mem_iff
    (x y : ThresholdGadgetVertex n m) :
    y ∈ typedOutNeighbors C x ↔ (x, y) ∈ thresholdGadgetEdges C := by
  simp [typedOutNeighbors]

theorem thresholdGraph_inNeighbors_mem_iff
    (x y : ThresholdGadgetVertex n m) :
    thresholdGadgetVertexEquiv n m x ∈
        (thresholdGraphOfPureCircuit C).inNeighbors
          (thresholdGadgetVertexEquiv n m y) ↔
      (x, y) ∈ thresholdGadgetEdges C := by
  simpa [ThresholdGraph.inNeighbors] using
    (thresholdGraph_edge_iff C x y)

theorem thresholdGraph_outNeighbors_mem_iff
    (x y : ThresholdGadgetVertex n m) :
    thresholdGadgetVertexEquiv n m y ∈
        (thresholdGraphOfPureCircuit C).outNeighbors
          (thresholdGadgetVertexEquiv n m x) ↔
      (x, y) ∈ thresholdGadgetEdges C := by
  simpa [ThresholdGraph.outNeighbors] using
    (thresholdGraph_edge_iff C x y)


/-- The numbered in-neighborhood is the image of the tagged one. -/
theorem thresholdGraph_inNeighbors_eq_map
    (y : ThresholdGadgetVertex n m) :
    (thresholdGraphOfPureCircuit C).inNeighbors
        (thresholdGadgetVertexEquiv n m y) =
      (typedInNeighbors C y).map
        (thresholdGadgetVertexEquiv n m).toEmbedding := by
  ext u
  constructor
  · intro hu
    refine Finset.mem_map.mpr
      ⟨(thresholdGadgetVertexEquiv n m).symm u, ?_, ?_⟩
    · apply (thresholdTypedInNeighbors_mem_iff C _ y).2
      apply (thresholdGraph_inNeighbors_mem_iff C _ y).1
      simpa using hu
    · exact (thresholdGadgetVertexEquiv n m).apply_symm_apply u
  · intro hu
    obtain ⟨x, hx, hxu⟩ := Finset.mem_map.mp hu
    rw [← hxu]
    exact (thresholdGraph_inNeighbors_mem_iff C x y).2
      ((thresholdTypedInNeighbors_mem_iff C x y).1 hx)

/-- The numbered out-neighborhood is the image of the tagged one. -/
theorem thresholdGraph_outNeighbors_eq_map
    (x : ThresholdGadgetVertex n m) :
    (thresholdGraphOfPureCircuit C).outNeighbors
        (thresholdGadgetVertexEquiv n m x) =
      (typedOutNeighbors C x).map
        (thresholdGadgetVertexEquiv n m).toEmbedding := by
  ext u
  constructor
  · intro hu
    refine Finset.mem_map.mpr
      ⟨(thresholdGadgetVertexEquiv n m).symm u, ?_, ?_⟩
    · apply (thresholdTypedOutNeighbors_mem_iff C x _).2
      apply (thresholdGraph_outNeighbors_mem_iff C x _).1
      simpa using hu
    · exact (thresholdGadgetVertexEquiv n m).apply_symm_apply u
  · intro hu
    obtain ⟨y, hy, hyu⟩ := Finset.mem_map.mp hu
    rw [← hyu]
    exact (thresholdGraph_outNeighbors_mem_iff C x y).2
      ((thresholdTypedOutNeighbors_mem_iff C x y).1 hy)

theorem thresholdGraph_inNeighbors_card
    (y : ThresholdGadgetVertex n m) :
    ((thresholdGraphOfPureCircuit C).inNeighbors
      (thresholdGadgetVertexEquiv n m y)).card =
      (typedInNeighbors C y).card := by
  rw [thresholdGraph_inNeighbors_eq_map C y]
  simp

theorem thresholdGraph_outNeighbors_card
    (x : ThresholdGadgetVertex n m) :
    ((thresholdGraphOfPureCircuit C).outNeighbors
      (thresholdGadgetVertexEquiv n m x)).card =
      (typedOutNeighbors C x).card := by
  rw [thresholdGraph_outNeighbors_eq_map C x]
  simp

end FairDivision.FE.Hardness
