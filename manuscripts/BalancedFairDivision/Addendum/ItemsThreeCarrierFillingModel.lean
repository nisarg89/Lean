import FairDivision.Topology.NerveConnectivity.FiniteFaceFilling

/-! An equivariant carrier with nested subspaces of one ambient target. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeCarrierFilling

open FairDivision.Topology FairDivision.Topology.NerveConnectivity

universe u v w

def faceImage {G : Type u} [Group G] {V : Type v} (action : G →* Equiv.Perm V)
    (g : G) (F : Finset V) : Finset V := F.map (action g).toEmbedding

set_option linter.deprecated false in
noncomputable def simplexAction {G : Type u} [Group G] {V : Type v} [Fintype V]
    (action : G →* Equiv.Perm V) (g : G) : stdSimplex ℝ V ≃ₜ stdSimplex ℝ V :=
  simplexIndexHomeomorph (action g)

/-- The source faces have free orbits. The target carrier of a face contains
the target carriers of its subfaces. -/
structure EquivariantCarrier (G : Type u) [Group G] (V : Type v)
    (Y : Type w) [TopologicalSpace Y] where
  source : G →* Equiv.Perm V
  target : G →* (Y ≃ₜ Y)
  complex : PreAbstractSimplicialComplex V
  carrier : Finset V → Set Y
  invariant : ∀ g F, F ∈ complex → faceImage source g F ∈ complex
  nested : ∀ F G, F ∈ complex → G ∈ complex → F ⊆ G → carrier F ⊆ carrier G
  equivariant : ∀ g F, F ∈ complex → ∀ y ∈ carrier F, target g y ∈ carrier (faceImage source g F)
  free : ∀ g F, F ∈ complex → faceImage source g F = F → g = 1

variable {G : Type u} [Group G] {V : Type v} {Y : Type w} [TopologicalSpace Y]

def InvariantSubcomplex (E : EquivariantCarrier G V Y) (A : PreAbstractSimplicialComplex V) : Prop :=
  ∀ g F, F ∈ A → faceImage E.source g F ∈ A

def IsCarriedMap [Fintype V] (E : EquivariantCarrier G V Y) {A : PreAbstractSimplicialComplex V}
    (f : C(simplicialRealization A, Y)) : Prop :=
  (∀ x, f x ∈ E.carrier (finiteSimplexSupport x.val)) ∧
  ∀ g x y, y.val = simplexAction E.source g x.val → f y = E.target g (f x)

/-- The full cells of one orbit and their nonempty subfaces. -/
def orbitComplex (E : EquivariantCarrier G V Y) (F : Finset V) : PreAbstractSimplicialComplex V where
  faces := {S | S.Nonempty ∧ ∃ g : G, S ⊆ faceImage E.source g F}
  isRelLowerSet_faces := by
    intro S hS
    obtain ⟨g, hg⟩ := hS.2
    exact ⟨hS.1, fun T hTS hT => ⟨hT, g, hTS.trans hg⟩⟩

end FairDivision.BF.Addendum.ItemsThreeCarrierFilling
