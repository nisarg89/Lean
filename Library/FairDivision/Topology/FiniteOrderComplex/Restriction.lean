import FairDivision.Topology.FiniteOrderComplex.Realization
import FairDivision.Topology.NerveConnectivity.RealizationEquiv

/-! Vertex restrictions of the finite order complex. -/

set_option autoImplicit false

namespace FairDivision.Topology.FiniteOrderComplex

open FairDivision.Topology.NerveConnectivity

/-- Restrict an order complex to the vertices satisfying a predicate. -/
def constrainedComplex {V : Type*} [Preorder V] (good : V → Prop) :
    PreAbstractSimplicialComplex V where
  faces := {face | face ∈ orderComplex V ∧ ∀ v ∈ face, good v}
  isRelLowerSet_faces := by
    intro face hface
    refine ⟨hface.1.1, ?_⟩
    intro smaller hsubset hnonempty
    exact ⟨((orderComplex V).isRelLowerSet_faces hface.1).2 hsubset hnonempty,
      fun v hv => hface.2 v (hsubset hv)⟩

/-- The realization on admissible vertices agrees with the constrained
subcomplex in the original ambient simplex. -/
noncomputable def restrictedOrderHomeomorph {V : Type*} [Fintype V] [PartialOrder V]
    (good : V → Prop) [Fintype {x : V // good x}] [Nonempty {x : V // good x}] :
    OrderPoint {x : V // good x} ≃ₜ simplicialRealization (constrainedComplex good) := by
  classical
  let restrict (v : V) : {x : V // good x} :=
    if hv : good v then ⟨v, hv⟩ else Classical.choice inferInstance
  have restrict_val (v : V) (hv : good v) : (restrict v).val = v := by simp [restrict, hv]
  refine realizationHomeomorphOfVertexMaps (orderComplex {x : V // good x})
    (constrainedComplex good) Subtype.val restrict ?_ ?_ ?_ ?_
  · intro F hF
    refine ⟨⟨hF.1.image _, ?_⟩, ?_⟩
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hF.2 a ha b hb
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.property
  · intro F hF
    refine ⟨hF.1.1.image _, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    change (restrict a).val ≤ (restrict b).val ∨ (restrict b).val ≤ (restrict a).val
    rw [restrict_val a (hF.2 a ha), restrict_val b (hF.2 b hb)]
    exact hF.1.2 a ha b hb
  · intro F _ v _
    apply Subtype.ext
    exact restrict_val v.val v.property
  · intro F hF v hv
    exact restrict_val v (hF.2 v hv)

end FairDivision.Topology.FiniteOrderComplex
