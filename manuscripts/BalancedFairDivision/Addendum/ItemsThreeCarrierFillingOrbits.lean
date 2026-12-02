import BalancedFairDivision.Addendum.ItemsThreeCarrierFillingModel
import FairDivision.Topology.NerveConnectivity.FiniteCellOrdering
import FairDivision.Topology.Volovikov.UniversalJoinRealization

/-! Combinatorics and coordinate maps for a free orbit attachment. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeCarrierFilling

open FairDivision.Topology FairDivision.Topology.NerveConnectivity

universe u v w

variable {G : Type u} [Group G] {V : Type v} {Y : Type w} [TopologicalSpace Y]

@[simp] theorem faceImage_one (action : G →* Equiv.Perm V) (F : Finset V) :
    faceImage action 1 F = F := by
  unfold faceImage
  rw [map_one]
  change F.map (Function.Embedding.refl V) = F
  exact Finset.map_refl

theorem faceImage_mul (action : G →* Equiv.Perm V) (a b : G) (F : Finset V) :
    faceImage action (a * b) F = faceImage action a (faceImage action b F) := by
  unfold faceImage
  rw [map_mul, Finset.map_map]
  rfl

@[simp] theorem faceImage_card (action : G →* Equiv.Perm V) (g : G) (F : Finset V) :
    (faceImage action g F).card = F.card := by
  simp [faceImage]

set_option linter.deprecated false in
@[simp] theorem simplexAction_one [Fintype V] (action : G →* Equiv.Perm V)
    (x : stdSimplex ℝ V) : simplexAction action 1 x = x := by
  change stdSimplex.map (action 1) x = x
  rw [map_one]
  exact stdSimplex.map_id_apply x

set_option linter.deprecated false in
theorem simplexAction_mul [Fintype V] (action : G →* Equiv.Perm V) (a b : G)
    (x : stdSimplex ℝ V) : simplexAction action (a * b) x =
      simplexAction action a (simplexAction action b x) := by
  change stdSimplex.map (action (a * b)) x = stdSimplex.map (action a) (stdSimplex.map (action b) x)
  rw [map_mul, stdSimplex.map_comp_apply]
  rfl

set_option linter.deprecated false in
theorem support_simplexAction [Fintype V] (action : G →* Equiv.Perm V) (g : G)
    (x : stdSimplex ℝ V) : finiteSimplexSupport (simplexAction action g x) =
      faceImage action g (finiteSimplexSupport x) := by
  classical
  change finiteSimplexSupport (stdSimplex.map (action g) x) = _
  rw [faceImage, Finset.map_eq_image]
  exact FairDivision.Topology.Volovikov.finiteSimplexSupport_map_equiv (action g) x

theorem faceImage_injective (E : EquivariantCarrier G V Y) {F : Finset V} (hF : F ∈ E.complex) :
    Function.Injective (fun g : G => faceImage E.source g F) := by
  intro a b hab
  change faceImage E.source a F = faceImage E.source b F at hab
  have hfix : faceImage E.source (b⁻¹ * a) F = F := by
    rw [faceImage_mul, hab, ← faceImage_mul, inv_mul_cancel, faceImage_one]
  have he := E.free _ _ hF hfix
  simpa [← mul_assoc] using congrArg (b * ·) he

theorem orbit_attach_subset (E : EquivariantCarrier G V Y) (A : PreAbstractSimplicialComplex V)
    (hA : A ≤ E.complex) (F : Finset V) (hF : F ∈ E.complex) :
    A ⊔ orbitComplex E F ≤ E.complex := by
  intro S hS
  rcases hS with ha | horbit
  · exact hA ha
  · obtain ⟨g, hsub⟩ := horbit.2
    exact (E.complex.isRelLowerSet_faces (E.invariant g F hF)).2 hsub horbit.1

theorem orbit_attach_invariant (E : EquivariantCarrier G V Y) (A : PreAbstractSimplicialComplex V)
    (ha : InvariantSubcomplex E A) (F : Finset V) :
    InvariantSubcomplex E (A ⊔ orbitComplex E F) := by
  intro g S hS
  rcases hS with hold | horbit
  · exact Or.inl (ha g S hold)
  · obtain ⟨a, hsub⟩ := horbit.2
    refine Or.inr ⟨Finset.map_nonempty.mpr horbit.1, g * a, ?_⟩
    rw [faceImage_mul]
    exact Finset.map_subset_map.mpr hsub

theorem orbit_attach_decreases [Fintype V] (E : EquivariantCarrier G V Y)
    (A : PreAbstractSimplicialComplex V) (F : Finset V) (hF : F ∈ E.complex) (missing : F ∉ A) :
    missingFaces (A ⊔ orbitComplex E F) E.complex ⊂ missingFaces A E.complex := by
  classical
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro S hS
    obtain ⟨hSK, hSnot⟩ := (mem_missingFaces_iff _ _ _).mp hS
    exact (mem_missingFaces_iff _ _ _).mpr ⟨hSK, fun hold => hSnot (Or.inl hold)⟩
  · intro eq
    have hm : F ∈ missingFaces A E.complex := (mem_missingFaces_iff _ _ _).mpr ⟨hF, missing⟩
    have added : F ∈ A ⊔ orbitComplex E F :=
      Or.inr ⟨(E.complex.isRelLowerSet_faces hF).1, 1, by simp⟩
    exact ((mem_missingFaces_iff _ _ _).mp (eq.symm ▸ hm)).2 added

end FairDivision.BF.Addendum.ItemsThreeCarrierFilling
