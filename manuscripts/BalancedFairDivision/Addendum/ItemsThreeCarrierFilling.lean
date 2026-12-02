import BalancedFairDivision.Addendum.ItemsThreeCarrierOrbitAttach

/-! Finite descent by missing face orbits gives the carried equivariant map. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeCarrierFilling

open FairDivision.Topology.NerveConnectivity

universe u v w

theorem exists_carried_equivariant_map
    {G : Type u} [Group G] [Fintype G] {V : Type v} [Fintype V]
    {Y : Type w} [TopologicalSpace Y] (E : EquivariantCarrier G V Y) (k : ℕ)
    (dim : ∀ F, F ∈ E.complex → F.card ≤ k + 2)
    (connected : ∀ F, F ∈ E.complex → NullConnectedSpace k ↥(E.carrier F)) :
    ∃ f : C(simplicialRealization E.complex, Y), IsCarriedMap E f := by
  classical
  have finish (number : ℕ) : ∀ (A : PreAbstractSimplicialComplex V),
      A ≤ E.complex → InvariantSubcomplex E A → (missingFaces A E.complex).card = number →
      ∀ f : C(simplicialRealization A, Y), IsCarriedMap E f →
        ∃ g : C(simplicialRealization E.complex, Y), IsCarriedMap E g := by
    induction number using Nat.strong_induction_on with
    | h number ih =>
      intro A hA invariant count f hf
      by_cases covered : E.complex ≤ A
      · have same : A = E.complex := le_antisymm hA covered
        subst A
        exact ⟨f, hf⟩
      · obtain ⟨F, hF, missing, _, smaller⟩ :=
          exists_minimal_missing_face_global A E.complex covered
        obtain ⟨g, hg, _⟩ := exists_carried_orbit_attach E A hA invariant F hF missing
          smaller k (dim F hF) (connected F hF) f hf
        have fewer : (missingFaces (A ⊔ orbitComplex E F) E.complex).card < number := by
          rw [← count]
          exact Finset.card_lt_card (orbit_attach_decreases E A F hF missing)
        exact ih _ fewer _ (orbit_attach_subset E A hA F hF)
          (orbit_attach_invariant E A invariant F) rfl g hg
  let empty : PreAbstractSimplicialComplex V := ⊥
  have noPoint (x : simplicialRealization empty) : False := x.property
  let initial : C(simplicialRealization empty, Y) := by
    refine ⟨fun x => (noPoint x).elim, ?_⟩
    rw [continuous_iff_isClosed]
    intro S _
    have h : (fun x : simplicialRealization empty => ((noPoint x).elim : Y)) ⁻¹' S = ∅ := by
      ext x
      exact (noPoint x).elim
    rw [h]
    exact isClosed_empty
  exact finish _ empty bot_le (fun _ _ h => False.elim h) rfl initial
    ⟨fun x => (noPoint x).elim, fun _ x => (noPoint x).elim⟩

end FairDivision.BF.Addendum.ItemsThreeCarrierFilling
