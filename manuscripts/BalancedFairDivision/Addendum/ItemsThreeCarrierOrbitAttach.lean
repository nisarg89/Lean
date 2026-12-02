import BalancedFairDivision.Addendum.ItemsThreeCarrierFillingOrbits
import BalancedFairDivision.Addendum.ItemsThreeCarrierFillingCell
import FairDivision.Topology.NerveConnectivity.FiniteClosedFamilyPasting

/-! Transport and paste one representative filling across a free orbit. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeCarrierFilling

open FairDivision.Topology FairDivision.Topology.NerveConnectivity

universe u v w

variable {G : Type u} [Group G] [Fintype G] {V : Type v} [Fintype V]
variable {Y : Type w} [TopologicalSpace Y]

set_option linter.deprecated false in
theorem exists_carried_orbit_attach (E : EquivariantCarrier G V Y)
    (A : PreAbstractSimplicialComplex V) (hA : A ≤ E.complex) (ha : InvariantSubcomplex E A)
    (F : Finset V) (hF : F ∈ E.complex) (missing : F ∉ A)
    (smaller : ∀ S : Finset V, S ∈ E.complex → S.card < F.card → S ∈ A)
    (k : ℕ) (dim : F.card ≤ k + 2) (connected : NullConnectedSpace k ↥(E.carrier F))
    (f : C(simplicialRealization A, Y)) (hf : IsCarriedMap E f) :
    ∃ extension : C(simplicialRealization (A ⊔ orbitComplex E F), Y),
      IsCarriedMap E extension ∧
      ∀ w : simplicialRealization A,
        extension ⟨w.val, (simplicialRealization_mono le_sup_left) w.property⟩ = f w := by
  classical
  obtain ⟨g, lands, agrees⟩ := exists_representative_filling E A hA F hF missing
    smaller k dim connected f hf
  let cell (a : G) := simplicialRealization (fullFaceComplex (faceImage E.source a F))
  have cellInK (a : G) : cell a ⊆ simplicialRealization E.complex :=
    simplicialRealization_mono (fullFaceComplex_le_of_mem _ _ (E.invariant a F hF))
  have reverseFace (a : G) : faceImage E.source a⁻¹ (faceImage E.source a F) = F := by
    rw [← faceImage_mul, inv_mul_cancel, faceImage_one]
  let back (a : G) : C(cell a, simplicialRealization (fullFaceComplex F)) := by
    refine ⟨fun x => ⟨simplexAction E.source a⁻¹ x.val, ?_⟩, ?_⟩
    · refine ⟨finiteSimplexSupport_nonempty _, ?_⟩
      rw [support_simplexAction, ← reverseFace a]
      exact Finset.map_subset_map.mpr x.property.2
    · exact ((simplexAction E.source a⁻¹).continuous.comp continuous_subtype_val).subtype_mk _
  let cellMap (a : G) : C(cell a, Y) :=
    ⟨fun x => E.target a (g (back a x)),
      (E.target a).continuous.comp (g.continuous.comp (back a).continuous)⟩
  have oldStable (a : G) (x : stdSimplex ℝ V) (hx : x ∈ simplicialRealization A) :
      simplexAction E.source a x ∈ simplicialRealization A := by
    change finiteSimplexSupport (simplexAction E.source a x) ∈ A
    rw [support_simplexAction]
    exact ha a _ hx
  have agreesOld (a : G) (x : stdSimplex ℝ V) (hx : x ∈ simplicialRealization A)
      (hc : x ∈ cell a) : f ⟨x, hx⟩ = cellMap a ⟨x, hc⟩ := by
    let oldBack : simplicialRealization A :=
      ⟨simplexAction E.source a⁻¹ x, oldStable a⁻¹ x hx⟩
    have hforward : x = simplexAction E.source a oldBack.val := by
      change x = simplexAction E.source a (simplexAction E.source a⁻¹ x)
      rw [← simplexAction_mul, mul_inv_cancel, simplexAction_one]
    calc
      f ⟨x, hx⟩ = E.target a (f oldBack) := hf.2 a oldBack ⟨x, hx⟩ hforward
      _ = cellMap a ⟨x, hc⟩ := congrArg (E.target a) (agrees oldBack (back a ⟨x, hc⟩) rfl)
  have interOld (a b : G) (different : a ≠ b) (x : stdSimplex ℝ V)
      (ha' : x ∈ cell a) (hb' : x ∈ cell b) : x ∈ simplicialRealization A := by
    have smallerSupport : (finiteSimplexSupport x).card < F.card := by
      by_contra! size
      have ea := Finset.eq_of_subset_of_card_le ha'.2 (by simpa using size)
      have eb := Finset.eq_of_subset_of_card_le hb'.2 (by simpa using size)
      exact different (faceImage_injective E hF (ea.symm.trans eb))
    exact smaller _ (cellInK a ha') smallerSupport
  have compatible : ClosedFamilyCompatible (simplicialRealization A) cell Finset.univ f cellMap := by
    refine ⟨fun a _ x hx hc => agreesOld a x hx hc, ?_⟩
    intro a _ b _ different x hca hcb
    have old := interOld a b different x hca hcb
    exact (agreesOld a x old hca).symm.trans (agreesOld b x old hcb)
  obtain ⟨paste, pasted⟩ := exists_closedFamilyPaste (simplicialRealization A) cell
    (simplicialRealization_isClosed A) (fun _ => simplicialRealization_isClosed _)
    f cellMap Finset.univ compatible
  let B := A ⊔ orbitComplex E F
  have union_eq : closedFamilyUnion (simplicialRealization A) cell Finset.univ =
      simplicialRealization B := by
    ext x
    rw [mem_closedFamilyUnion_iff]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases h with hx | ⟨a, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx.1, a, hx.2⟩
    · intro h
      rcases h with hx | ⟨hne, a, hsub⟩
      · exact Or.inl hx
      · exact Or.inr ⟨a, hne, hsub⟩
  let incl : C(simplicialRealization B,
      closedFamilyUnion (simplicialRealization A) cell Finset.univ) :=
    ContinuousMap.inclusion (by rw [union_eq])
  let result := paste.comp incl
  have resultOld (x : simplicialRealization B) (hx : x.val ∈ simplicialRealization A) :
      result x = f ⟨x.val, hx⟩ := pasted.1 ⟨x.val, hx⟩
  have resultCell (x : simplicialRealization B) (a : G) (hx : x.val ∈ cell a) :
      result x = cellMap a ⟨x.val, hx⟩ := pasted.2 a (Finset.mem_univ a) ⟨x.val, hx⟩
  have hasCell (x : simplicialRealization B) (hx : x.val ∉ simplicialRealization A) :
      ∃ a, x.val ∈ cell a := by
    have hsupport : finiteSimplexSupport x.val ∈ A ∨
        finiteSimplexSupport x.val ∈ orbitComplex E F := x.property
    obtain ⟨hne, a, hsub⟩ := hsupport.resolve_left hx
    exact ⟨a, hne, hsub⟩
  refine ⟨result, ⟨?_, ?_⟩, fun w => resultOld _ w.property⟩
  · intro x
    by_cases hx : x.val ∈ simplicialRealization A
    · rw [resultOld x hx]
      exact hf.1 ⟨x.val, hx⟩
    obtain ⟨a, hc⟩ := hasCell x hx
    have full : finiteSimplexSupport x.val = faceImage E.source a F := by
      by_contra! unequal
      have hsub : finiteSimplexSupport x.val ⊂ faceImage E.source a F :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hc.2, unequal⟩
      have hsmaller : (finiteSimplexSupport x.val).card < F.card := by
        simpa using Finset.card_lt_card hsub
      exact hx (smaller _ (cellInK a hc) hsmaller)
    rw [full, resultCell x a hc]
    exact E.equivariant a F hF _ (lands (back a ⟨x.val, hc⟩))
  · intro a x y hxy
    by_cases hx : x.val ∈ simplicialRealization A
    · have hy : y.val ∈ simplicialRealization A := hxy.symm ▸ oldStable a x.val hx
      rw [resultOld x hx, resultOld y hy]
      exact hf.2 a ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
    obtain ⟨b, hcb⟩ := hasCell x hx
    have hcy : y.val ∈ cell (a * b) := by
      refine ⟨finiteSimplexSupport_nonempty _, ?_⟩
      rw [hxy, support_simplexAction, faceImage_mul]
      exact Finset.map_subset_map.mpr hcb.2
    rw [resultCell x b hcb, resultCell y (a * b) hcy]
    change E.target (a * b) (g (back (a * b) ⟨y.val, hcy⟩)) =
      E.target a (E.target b (g (back b ⟨x.val, hcb⟩)))
    rw [map_mul, Homeomorph.mul_apply]
    apply congrArg (fun z => E.target a (E.target b (g z)))
    apply Subtype.ext
    change simplexAction E.source (a * b)⁻¹ y.val = simplexAction E.source b⁻¹ x.val
    rw [hxy, ← simplexAction_mul]
    simp [mul_inv_rev, mul_assoc]

end FairDivision.BF.Addendum.ItemsThreeCarrierFilling
