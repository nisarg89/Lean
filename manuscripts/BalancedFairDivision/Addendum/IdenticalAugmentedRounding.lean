import BalancedFairDivision.Addendum.IdenticalDummyBasisLift
import BalancedFairDivision.Addendum.IdenticalItemsRankCertificate
import BalancedFairDivision.Addendum.IdenticalHeadlineAssembly
import BalancedFairDivision.Addendum.IdenticalRestrictedWitnessBridge

/-! Positive-dummy rounding of approximate basis-polytope rows. -/

open scoped BigOperators ENat

namespace FairDivision.BF.Addendum.IdenticalAugmentedRounding

open BalancedFairDivision.Addendum.IdenticalDummyBasisLift
open BalancedFairDivision.Addendum.IdenticalItemsSmallRank
open IdenticalItemsMatroidUnion IdenticalHeadlineAssembly

variable {n m d q : ℕ}

private def lifted (d : ℕ) (M : Matroid (Option (Fin m))) : Matroid (Fin m ⊕ Fin d) :=
  M.comapOn Set.univ dummyProjection

private theorem lifted_isBase_iff (hd : 0 < d) (M : Matroid (Option (Fin m)))
    (B : Set (Fin m ⊕ Fin d)) :
    (lifted d M).IsBase B ↔ M.IsBase (dummyProjection '' B) ∧ Set.InjOn dummyProjection B := by
  have surj : Set.SurjOn (dummyProjection (m := m) (d := d)) Set.univ M.E := by
    intro item _
    cases item with
    | none => exact ⟨Sum.inr ⟨0, hd⟩, Set.mem_univ _, rfl⟩
    | some i => exact ⟨Sum.inl i, Set.mem_univ _, rfl⟩
  simpa [lifted] using (Matroid.comapOn_isBase_iff_of_surjOn (B := B) surj)

private theorem lifted_rank (hd : 0 < d) (M : Matroid (Option (Fin m))) :
    (lifted d M).eRank = M.eRank := by
  obtain ⟨B, hb⟩ := (lifted d M).exists_isBase
  obtain ⟨hproject, hinj⟩ := (lifted_isBase_iff hd M B).mp hb
  rw [← hb.encard_eq_eRank, ← hproject.encard_eq_eRank, hinj.encard_image]

private theorem sum_abs_splitWeights (hd : 0 < d) (x y : Option (Fin m) → ℝ) :
    ∑ item, |splitWeights d x item - splitWeights d y item| =
      ∑ item, |x item - y item| := by
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  change (∑ item : Fin m, |x (some item) - y (some item)|) +
    (∑ _ : Fin d, |x none / d - y none / d|) = _
  rw [← sub_div, abs_div, abs_of_pos hpos]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]
  rw [mul_comm (d : ℝ), div_mul_cancel₀ _ hpos.ne']

private theorem rank_cover_of_polytope_rows {Item : Type} [Fintype Item] [DecidableEq Item]
    [Nonempty (Fin n)] (M : Fin n → Matroid Item) (row approx : Fin n → Item → ℝ)
    (hpoly : ∀ i, approx i ∈ basisPolytope (M i))
    (hcol : ∀ item, ∑ i, row i item = 1)
    (herr : ∀ i, ∑ item, |row i item - approx i item| < 1 / (n : ℝ))
    (test : Finset Item) : test.card ≤ ∑ i, subsetRank (M i) test := by
  classical
  let vertices (i : Fin n) : (basisIndicators (M i)).Finite :=
    (Set.toFinite {B | (M i).IsBase B}).image basisIndicator
  have hmix (i : Fin n) : ∃ w : (Item → ℝ) → ℝ,
      (∀ z ∈ basisIndicators (M i), 0 ≤ w z) ∧
      ∑ z ∈ (vertices i).toFinset, w z = 1 ∧
      (vertices i).toFinset.centerMass w id = approx i := by
    have h := hpoly i
    rw [basisPolytope, (vertices i).convexHull_eq] at h
    exact h
  choose w hw htotal hcenter using hmix
  let B (i : Fin n) (z : Item → ℝ) : Finset Item :=
    if h : z ∈ basisIndicators (M i) then (Set.toFinite h.choose).toFinset else ∅
  have hB (i : Fin n) (z : Item → ℝ) (hz : z ∈ (vertices i).toFinset) :
      (M i).IsBase (B i z : Set Item) ∧ basisIndicator (B i z : Set Item) = z := by
    have h : z ∈ basisIndicators (M i) := ((vertices i).mem_toFinset).mp hz
    simpa [B, h, Set.Finite.coe_toFinset] using h.choose_spec
  apply IdenticalItemsRankCertificate.card_le_sum_subsetRank M
    (fun i => (vertices i).toFinset) B w row approx
    (fun i z hz => (hB i z hz).1)
    (fun i z hz => hw i z ((vertices i).mem_toFinset.mp hz)) htotal ?_ hcol ?_ test
  · intro i item
    have h := hcenter i
    rw [Finset.centerMass_eq_of_sum_1 _ _ (htotal i)] at h
    rw [← h, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [id_eq, Pi.smul_apply, smul_eq_mul]
    rw [← congrFun (hB i z hz).2 item]
    by_cases hm : item ∈ B i z <;> simp [basisIndicator, hm]
  · simpa using herr

/-- Round all rows simultaneously. Each lifted part has size `q`, projects injectively
onto an original basis, and retains its specified threshold in `J`. -/
theorem exists_projected_basis_partition (hn : 0 < n) (hd : 0 < d)
    (hcount : m + d = n * q)
    (M : Fin n → Matroid (Option (Fin m))) (hRank : ∀ i, (M i).eRank = (q : ℕ∞))
    (J : Set (Option (Fin m)) → Set ℝ) (t : Fin n → ℝ)
    (hJ : ∀ i B, (M i).IsBase B → t i ∈ J B)
    (row approx : Fin n → Option (Fin m) → ℝ)
    (hpoly : ∀ i, approx i ∈ basisPolytope (M i))
    (hreal : ∀ g, ∑ i, row i (some g) = 1)
    (hdummy : ∑ i, row i none = (d : ℝ))
    (herr : ∀ i, ∑ item, |row i item - approx i item| < 1 / (n : ℝ)) :
    ∃ part : Fin n → Finset (Fin m ⊕ Fin d),
      IndependentPartition (fun i => (M i).comapOn Set.univ dummyProjection) Finset.univ part ∧
      ∀ i, (part i).card = q ∧ Set.InjOn dummyProjection (↑(part i) : Set (Fin m ⊕ Fin d)) ∧
        (M i).IsBase (dummyProjection (d := d) '' ↑(part i)) ∧
        t i ∈ J (dummyProjection (d := d) '' ↑(part i)) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcol (g : Fin m ⊕ Fin d) : ∑ i, splitWeights d (row i) g = 1 := by
    cases g with
    | inl g => exact hreal g
    | inr g =>
      change (∑ i, row i none / (d : ℝ)) = 1
      have hz : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [← Finset.sum_div, hdummy, div_self hz]
  have hcover : ∀ test : Finset (Fin m ⊕ Fin d), test.card ≤
      ∑ i, subsetRank (lifted d (M i)) test :=
    rank_cover_of_polytope_rows (fun i => lifted d (M i))
      (fun i => splitWeights d (row i)) (fun i => splitWeights d (approx i))
      (fun i => mem_basisPolytope_comapOn hd (hpoly i)) hcol
      (fun i => (sum_abs_splitWeights hd (row i) (approx i)).symm ▸ herr i)
  have hr (i : Fin n) : (lifted d (M i)).eRank = (q : ℕ∞) :=
    (lifted_rank hd (M i)).trans (hRank i)
  obtain ⟨part, hp, hsize⟩ := exists_balanced_independentPartition (fun i => lifted d (M i))
    Finset.univ q (by simpa using hcount) (fun i => by simpa [Matroid.eRk_univ_eq] using hr i)
    (fun test _ => hcover test)
  refine ⟨part, hp, fun i => ?_⟩
  have hb : (lifted d (M i)).IsBase (part i : Set _) := by
    apply (hp.indep i).isBase_of_eRk_ge (part i).finite_toSet
    rw [(hp.indep i).eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hsize i, hr i]
  obtain ⟨hb', hi⟩ := (lifted_isBase_iff hd (M i) _).mp hb
  exact ⟨hsize i, hi, hb', hJ i _ hb'⟩

open Recording
open BalancedFairDivision.Addendum.IdenticalHeadlineAdjacentJ (faithfulJ)

/-- Forget the identities of dummy labels in a bundle in the witness bridge's numbering. -/
def projectLabel : Fin (m + d) → Option (Fin m) :=
  dummyProjection ∘ (finSumFinEquiv (m := m) (n := d)).symm

private noncomputable def projectedRealPart (C : Set (Option (Fin m))) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun g => some g ∈ C)

/-- The restricted deletion interval on the projected ground set. -/
noncomputable def projectedRestrictedJ (v : Finset (Fin m) → ℝ)
    (B : Set (Option (Fin m))) : Set ℝ :=
  faithfulJ (fun C => v (projectedRealPart C))
    (fun C => HasAtMostIntervals 2 (projectedRealPart C)) B

private theorem projectedRealPart_image (C : Set (Fin (m + d))) :
    projectedRealPart (projectLabel '' C) = Recording.realPart (Set.toFinite C).toFinset := by
  classical
  ext g
  have preimage (z : Fin (m + d)) : projectLabel z = some g ↔ z = Fin.castAdd d g := by
    constructor
    · intro h
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := m) (n := d)).surjective z
      cases z with
      | inl i =>
        have hi : some i = some g := by simpa [projectLabel, dummyProjection] using h
        rw [← Option.some.inj hi, finSumFinEquiv_apply_left]
      | inr i => simp [projectLabel, dummyProjection] at h
    · rintro rfl
      simp [projectLabel, dummyProjection]
  simp only [projectedRealPart, Recording.realPart, Finset.mem_filter, Finset.mem_univ,
    true_and, Set.Finite.mem_toFinset, Set.mem_image, preimage]
  change (∃ z, z ∈ C ∧ z = Fin.castAdd d g) ↔ Fin.castAdd d g ∈ C
  simp

private theorem deletion_images {B : Set (Fin (m + d))} (hinj : Set.InjOn projectLabel B)
    {e : Fin (m + d)} (he : e ∈ B) :
    projectLabel '' (B \ {e}) = (projectLabel '' B) \ {projectLabel e} := by
  rw [hinj.image_sdiff_subset (Set.singleton_subset_iff.mpr he), Set.image_singleton]

private theorem projectedJ_eq (v : Finset (Fin m) → ℝ) (B : Finset (Fin (m + d)))
    (hinj : Set.InjOn projectLabel (B : Set (Fin (m + d)))) :
    projectedRestrictedJ v (projectLabel (d := d) '' ↑B) = identicalRestrictedDeletionJ v B := by
  classical
  let score₁ (C : Set (Option (Fin m))) := v (projectedRealPart C)
  let score₂ (C : Set (Fin (m + d))) := v (Recording.realPart (Set.toFinite C).toFinset)
  let good₁ (C : Set (Option (Fin m))) := HasAtMostIntervals 2 (projectedRealPart C)
  let good₂ (C : Set (Fin (m + d))) := identicalDeletionAdmissible C
  let S := projectLabel '' (B : Set (Fin (m + d)))
  let low₁ := score₁ '' {C | ∃ e ∈ S, C = S \ {e} ∧ good₁ C}
  let low₂ := score₂ '' identicalDeletionCandidates B
  have hscore (C : Set (Fin (m + d))) : score₁ (projectLabel '' C) = score₂ C :=
    congrArg v (projectedRealPart_image C)
  have hgood (C : Set (Fin (m + d))) : good₁ (projectLabel '' C) ↔ good₂ C := by
    change HasAtMostIntervals 2 (projectedRealPart (projectLabel '' C)) ↔
      HasAtMostIntervals 2 (Recording.realPart (Set.toFinite C).toFinset)
    rw [projectedRealPart_image]
  have h : low₁ = low₂ := by
    ext r
    constructor
    · rintro ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl, hg⟩, rfl⟩
      have himage := deletion_images hinj he
      exact ⟨_, ⟨e, he, rfl, (hgood _).mp (himage.symm ▸ hg)⟩,
        (hscore _).symm.trans (congrArg score₁ himage)⟩
    · rintro ⟨_, ⟨e, he, rfl, hg⟩, rfl⟩
      have himage := deletion_images hinj he
      exact ⟨_, ⟨projectLabel e, ⟨e, he, rfl⟩, himage, (hgood _).mpr hg⟩, hscore _⟩
  change Set.Icc (sInf low₁) (sSup low₁) = Set.Icc (sInf low₂) (sSup low₂)
  rw [h]

/-- Round into an allocation in the witness bridge's `Fin (m+d)` numbering. Each bundle
contains at most one dummy, projects to a basis, and keeps its own restricted threshold. -/
theorem exists_augmented_allocation (hn : 0 < n) (hd : 0 < d) (hcount : m + d = n * q)
    (M : Fin n → Matroid (Option (Fin m))) (hRank : ∀ i, (M i).eRank = (q : ℕ∞))
    (v : Finset (Fin m) → ℝ) (t : Fin n → ℝ)
    (hJ : ∀ i B, (M i).IsBase B → t i ∈ projectedRestrictedJ v B)
    (row approx : Fin n → Option (Fin m) → ℝ)
    (hpoly : ∀ i, approx i ∈ basisPolytope (M i))
    (hreal : ∀ g, ∑ i, row i (some g) = 1)
    (hdummy : ∑ i, row i none = (d : ℝ))
    (herr : ∀ i, ∑ item, |row i item - approx i item| < 1 / (n : ℝ)) :
    ∃ A : Allocation n (m + d), ∀ i, (bundle A i).card = q ∧
      (bundle A i ∩ dummyLabels m d).card ≤ 1 ∧
      (M i).IsBase (projectLabel (d := d) '' ↑(bundle A i)) ∧
      t i ∈ identicalRestrictedDeletionJ v (bundle A i) := by
  classical
  obtain ⟨part, hp, hparts⟩ := exists_projected_basis_partition hn hd hcount M hRank
    (projectedRestrictedJ v) t hJ row approx hpoly hreal hdummy herr
  let e : Fin m ⊕ Fin d ≃ Fin (m + d) := finSumFinEquiv
  have hex (g : Fin (m + d)) : ∃ i, e.symm g ∈ part i := by
    have h : e.symm g ∈ Finset.univ.biUnion part := by rw [hp.cover]; simp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact ⟨i, hi⟩
  let A : Allocation n (m + d) := fun g => (hex g).choose
  have hA (g : Fin (m + d)) : e.symm g ∈ part (A g) := (hex g).choose_spec
  have hbundle (i : Fin n) : bundle A i = (part i).map e.toEmbedding := by
    ext g
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      exact ⟨e.symm g, h ▸ hA g, e.apply_symm_apply g⟩
    · rintro ⟨g, hg, rfl⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hp.disjoint (by simp) (by simp) hne)
        (hA (e g)) (by simpa using hg)
  refine ⟨A, fun i => ?_⟩
  obtain ⟨hsize, hi, hb, ht⟩ := hparts i
  have hm (g : Fin (m + d)) : g ∈ bundle A i ↔ e.symm g ∈ part i := by
    rw [hbundle, Finset.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hg
      exact ⟨e.symm g, hg, e.apply_symm_apply g⟩
  have hinj : Set.InjOn projectLabel (bundle A i : Set (Fin (m + d))) := by
    intro a ha b hb hab
    exact e.symm.injective (hi ((hm a).mp ha) ((hm b).mp hb) hab)
  have himage : projectLabel '' (bundle A i : Set (Fin (m + d))) =
      dummyProjection '' (part i : Set (Fin m ⊕ Fin d)) := by
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨e.symm g, (hm g).mp hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨e g, (hm (e g)).mpr (by simpa using hg), ?_⟩
      change dummyProjection (e.symm (e g)) = dummyProjection g
      rw [e.symm_apply_apply]
  have dummy_none {g : Fin (m + d)} (hg : g ∈ dummyLabels m d) :
      projectLabel g = (none : Option (Fin m)) := by
    obtain ⟨g, rfl⟩ := e.surjective g
    cases g with
    | inl j =>
      have h := (mem_dummyLabels_iff _).mp hg
      change m ≤ (e (Sum.inl j)).val at h
      have hj : (e (Sum.inl j)).val = j.val := rfl
      exact (j.isLt.not_ge (hj ▸ h)).elim
    | inr j =>
      change dummyProjection (e.symm (e (Sum.inr j))) = none
      rw [e.symm_apply_apply]
      rfl
  refine ⟨by rw [hbundle, Finset.card_map, hsize], ?_, himage.symm ▸ hb, ?_⟩
  · apply Finset.card_le_one_iff.mpr
    intro a b ha hz
    obtain ⟨ha, had⟩ := Finset.mem_inter.mp ha
    obtain ⟨hz, hzd⟩ := Finset.mem_inter.mp hz
    exact hinj ha hz ((dummy_none had).trans (dummy_none hzd).symm)
  · rw [← projectedJ_eq v _ hinj, himage]
    exact ht

end FairDivision.BF.Addendum.IdenticalAugmentedRounding
