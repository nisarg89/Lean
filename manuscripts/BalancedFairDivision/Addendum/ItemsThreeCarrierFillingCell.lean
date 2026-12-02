import BalancedFairDivision.Addendum.ItemsThreeCarrierFillingModel

/-! Fill a representative simplex inside its own carrier. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeCarrierFilling

open FairDivision.Topology FairDivision.Topology.NerveConnectivity

universe u v w

variable {G : Type u} [Group G] {V : Type v} [Fintype V]
variable {Y : Type w} [TopologicalSpace Y]

theorem exists_representative_filling (E : EquivariantCarrier G V Y)
    (A : PreAbstractSimplicialComplex V) (hA : A ≤ E.complex)
    (F : Finset V) (hF : F ∈ E.complex) (missing : F ∉ A)
    (smaller : ∀ S : Finset V, S ∈ E.complex → S.card < F.card → S ∈ A)
    (k : ℕ) (dim : F.card ≤ k + 2) (connected : NullConnectedSpace k ↥(E.carrier F))
    (f : C(simplicialRealization A, Y)) (hf : IsCarriedMap E f) :
    ∃ g : C(simplicialRealization (fullFaceComplex F), Y),
      (∀ x, g x ∈ E.carrier F) ∧
      ∀ (xOld : simplicialRealization A) (xCell : simplicialRealization (fullFaceComplex F)),
        xOld.val = xCell.val → f xOld = g xCell := by
  have hface := E.complex.isRelLowerSet_faces hF
  by_cases small : F.card ≤ 1
  · obtain ⟨point⟩ := connected.1
    refine ⟨ContinuousMap.const _ point.val, fun _ => point.property, ?_⟩
    intro xOld xCell heq
    have oldSupport : finiteSimplexSupport xCell.val ∈ A := heq ▸ xOld.property
    have contained : finiteSimplexSupport xCell.val ⊆ F := xCell.property.2
    have positive := Finset.card_pos.mpr (finiteSimplexSupport_nonempty xCell.val)
    have equal := Finset.eq_of_subset_of_card_le contained (show F.card ≤ _ by omega)
    exact (missing (equal ▸ oldSupport)).elim
  · have proper (S : Finset V) (hne : S.Nonempty) (hS : S ⊂ F) : S ∈ A :=
      smaller S (hface.2 hS.subset hne) (Finset.card_lt_card hS)
    let inc : C(simplicialRealization (boundaryFaceComplex F), simplicialRealization A) :=
      ContinuousMap.inclusion (simplicialRealization_mono (boundaryFaceComplex_le_of_proper A F proper))
    have lands (x : simplicialRealization (boundaryFaceComplex F)) : f (inc x) ∈ E.carrier F :=
      E.nested _ F (hA (inc x).property) hF x.property.2.subset (hf.1 (inc x))
    let boundary : C(simplicialRealization (boundaryFaceComplex F), ↥(E.carrier F)) :=
      ⟨fun x => ⟨f (inc x), lands x⟩, (f.continuous.comp inc.continuous).subtype_mk _⟩
    let j := F.card - 2
    have hcard : F.card = j + 2 := by dsimp [j]; omega
    have hj : j ≤ k := by dsimp [j]; omega
    obtain ⟨g, hg⟩ := exists_fullFace_cellFilling F hface.1 j hcard connected hj boundary
    refine ⟨⟨fun x => (g x).val, continuous_subtype_val.comp g.continuous⟩,
      fun x => (g x).property, ?_⟩
    intro xOld xCell heq
    have old : xCell.val ∈ simplicialRealization A := heq ▸ xOld.property
    have inter : xCell.val ∈ simplicialRealization (A ⊓ fullFaceComplex F) := ⟨old, xCell.property⟩
    rw [inf_fullFaceComplex_eq_boundary A F proper missing] at inter
    have hvalue : g xCell = boundary ⟨xCell.val, inter⟩ := hg ⟨xCell.val, inter⟩
    calc
      f xOld = (boundary ⟨xCell.val, inter⟩).val := congrArg f (Subtype.ext heq)
      _ = (g xCell).val := congrArg Subtype.val hvalue.symm

end FairDivision.BF.Addendum.ItemsThreeCarrierFilling
