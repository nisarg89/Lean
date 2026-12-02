import BalancedFairDivision.Addendum.IdenticalAugmentedRounding
import BalancedFairDivision.Addendum.IdenticalHeadlineBoundaryDelete
import BalancedFairDivision.Addendum.IdenticalOverlapWitnessBridge

/-! The zero-dummy face and a common rounding interface for both dummy counts. -/

open scoped BigOperators ENat
open Matroid

namespace FairDivision.BF.Addendum.IdenticalRounding

open BalancedFairDivision.Addendum.IdenticalItemsSmallRank
open IdenticalAugmentedRounding (projectLabel projectedRestrictedJ)
open IdenticalItemsMatroidUnion IdenticalHeadlineAssembly Recording

variable {n m d q : ℕ}

private theorem exists_base_avoiding_zero {Item : Type} {M : Matroid Item} {e : Item}
    {x : Item → ℝ} (hx : x ∈ basisPolytope M) (hzero : x e = 0) :
    ∃ B, M.IsBase B ∧ e ∉ B := by
  classical
  by_contra! h
  obtain ⟨ι, _, w, z, _, hw, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hcoord (i : ι) : z i e = 1 := by
    obtain ⟨B, hB, heq⟩ := hz i
    rw [← heq]
    simp [basisIndicator, h B hB]
  have hone := congrFun hsum e
  simp only [Finset.sum_apply, Pi.smul_apply, hcoord, smul_eq_mul, mul_one, hw, hzero] at hone
  exact one_ne_zero hone

private theorem zero_face {M : Matroid (Option (Fin m))} {x : Option (Fin m) → ℝ}
    (hx : x ∈ basisPolytope M) (hzero : x none = 0) :
    x ∈ basisPolytope (M ＼ {none}) ∧ ∀ B, (M ＼ {none}).IsBase B → M.IsBase B := by
  classical
  by_cases hground : none ∈ M.E
  · obtain ⟨B, hB, hnot⟩ := exists_base_avoiding_zero hx hzero
    have hco : M.Coindep {none} :=
      (Matroid.coindep_iff_exists (Set.singleton_subset_iff.mpr hground)).mpr
        ⟨B, hB, fun e he => ⟨hB.subset_ground he, by
          intro h
          rw [Set.mem_singleton_iff.mp h] at he
          exact hnot he⟩⟩
    exact ⟨IdenticalHeadlineBoundaryDelete.basisPolytope_delete_singleton_of_zero hco x hx hzero,
      fun _ hb => (hco.delete_isBase_iff.mp hb).1⟩
  · rw [Matroid.deleteElem_eq_self hground]
    exact ⟨hx, fun _ hb => hb⟩

private def realMatroid (M : Matroid (Option (Fin m))) : Matroid (Fin m) :=
  (M ＼ {none}).comapOn Set.univ some

private theorem realMatroid_isBase_iff (M : Matroid (Option (Fin m))) (B : Set (Fin m)) :
    (realMatroid M).IsBase B ↔ (M ＼ {none}).IsBase (some '' B) := by
  have hsurj : Set.SurjOn (some : Fin m → Option (Fin m)) Set.univ (M ＼ {none}).E := by
    intro x hx
    cases x with
    | none => exact False.elim (hx.2 (Set.mem_singleton _))
    | some g => exact ⟨g, Set.mem_univ _, rfl⟩
  have hinj : Set.InjOn (some : Fin m → Option (Fin m)) B := by
    intro _ _ _ _ h
    exact Option.some.inj h
  simpa [realMatroid, hinj] using (Matroid.comapOn_isBase_iff_of_surjOn (B := B) hsurj)

private theorem noDummy_projectLabel (g : Fin m) :
    projectLabel (m := m) (d := 0) g = some g := by
  change BalancedFairDivision.Addendum.IdenticalDummyBasisLift.dummyProjection
    (finSumFinEquiv.symm (Fin.castAdd 0 g)) = some g
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem exists_real_rounding (hn : 0 < n) (hcount : m = n * q)
    (M : Fin n → Matroid (Option (Fin m))) (hRank : ∀ i, (M i).eRank = (q : ℕ∞))
    (row approx : Fin n → Option (Fin m) → ℝ)
    (hpoly : ∀ i, approx i ∈ basisPolytope (M i)) (hzero : ∀ i, approx i none = 0)
    (hreal : ∀ g, ∑ i, row i (some g) = 1)
    (herr : ∀ i, ∑ item, |row i item - approx i item| < 1 / (n : ℝ)) :
    ∃ A : Allocation n m, ∀ i, (bundle A i).card = q ∧
      (M i).IsBase (some '' (↑(bundle A i) : Set (Fin m))) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D (i : Fin n) := M i ＼ {none}
  let N (i : Fin n) := realMatroid (M i)
  have hface (i : Fin n) := zero_face (hpoly i) (hzero i)
  let vertices (i : Fin n) : (basisIndicators (D i)).Finite :=
    (Set.toFinite {B | (D i).IsBase B}).image basisIndicator
  have hmix (i : Fin n) : ∃ w : (Option (Fin m) → ℝ) → ℝ,
      (∀ z ∈ basisIndicators (D i), 0 ≤ w z) ∧
      ∑ z ∈ (vertices i).toFinset, w z = 1 ∧
      (vertices i).toFinset.centerMass w id = approx i := by
    have h : approx i ∈ basisPolytope (D i) := (hface i).1
    rw [basisPolytope, (vertices i).convexHull_eq] at h
    exact h
  choose w hw htotal hcenter using hmix
  let B (i : Fin n) (z : Option (Fin m) → ℝ) : Finset (Fin m) :=
    if h : z ∈ basisIndicators (D i) then (Set.toFinite (some ⁻¹' h.choose)).toFinset else ∅
  have hB (i : Fin n) (z : Option (Fin m) → ℝ) (hz : z ∈ (vertices i).toFinset) :
      (N i).IsBase (B i z : Set (Fin m)) ∧
      ∀ g : Fin m, basisIndicator (B i z : Set (Fin m)) g = z (some g) := by
    have h : z ∈ basisIndicators (D i) := ((vertices i).mem_toFinset).mp hz
    have hc : (↑(B i z) : Set (Fin m)) = some ⁻¹' h.choose := by
      unfold B
      rw [dite_eq_left h, Set.Finite.coe_toFinset]
    have hrange : h.choose ⊆ Set.range (some : Fin m → Option (Fin m)) := by
      intro y hy
      cases y with
      | none => exact ((h.choose_spec.1.subset_ground hy).2 (Set.mem_singleton _)).elim
      | some g => exact ⟨g, rfl⟩
    refine ⟨(realMatroid_isBase_iff (M i) _).mpr ?_, fun g => ?_⟩
    · rw [hc, Set.image_preimage_eq_of_subset hrange]
      exact h.choose_spec.1
    · rw [hc]
      exact congrFun h.choose_spec.2 (some g)
  have herr' (i : Fin n) : ∑ g : Fin m, |row i (some g) - approx i (some g)| < 1 / (n : ℝ) := by
    have h := herr i
    rw [Fintype.sum_option] at h
    exact (le_add_of_nonneg_left (abs_nonneg (row i none - approx i none))).trans_lt h
  have hcover (test : Finset (Fin m)) : test.card ≤ ∑ i, subsetRank (N i) test := by
    apply IdenticalItemsRankCertificate.card_le_sum_subsetRank N
      (fun i => (vertices i).toFinset) B w
      (fun i g => row i (some g)) (fun i g => approx i (some g))
      (fun i z hz => (hB i z hz).1) (fun i z hz => hw i z ((vertices i).mem_toFinset.mp hz))
      htotal ?_ hreal (by simpa using herr') test
    intro i g
    have h := hcenter i
    rw [Finset.centerMass_eq_of_sum_1 _ _ (htotal i)] at h
    rw [← h, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [Pi.smul_apply, smul_eq_mul, id_eq]
    rw [← (hB i z hz).2 g]
    by_cases hg : g ∈ B i z <;> simp [basisIndicator, hg]
  have hr (i : Fin n) : (N i).eRank = (q : ℕ∞) := by
    obtain ⟨C, hC⟩ := (N i).exists_isBase
    have hb := (hface i).2 _ ((realMatroid_isBase_iff (M i) C).mp hC)
    have hinj : Function.Injective (some : Fin m → Option (Fin m)) := fun _ _ => Option.some.inj
    rw [← hC.encard_eq_eRank, ← hRank i, ← hb.encard_eq_eRank, hinj.encard_image]
  obtain ⟨part, hp, hsize⟩ := exists_balanced_independentPartition N Finset.univ q
    (by simpa using hcount) (fun i => by simpa [Matroid.eRk_univ_eq] using hr i)
    (fun test _ => hcover test)
  have hex (g : Fin m) : ∃ i, g ∈ part i := by
    have h : g ∈ Finset.univ.biUnion part := by rw [hp.cover]; simp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact ⟨i, hi⟩
  let A : Allocation n m := fun g => (hex g).choose
  have hA (g : Fin m) : g ∈ part (A g) := (hex g).choose_spec
  have hbundle (i : Fin n) : bundle A i = part i := by
    ext g
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => h ▸ hA g, fun h => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hp.disjoint (by simp) (by simp) hne) (hA g) h
  refine ⟨A, fun i => ?_⟩
  rw [hbundle]
  refine ⟨hsize i, (hface i).2 _ ((realMatroid_isBase_iff (M i) _).mp ?_)⟩
  apply (hp.indep i).isBase_of_eRk_ge (part i).finite_toSet
  rw [(hp.indep i).eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hsize i, hr i]

/-- Round approximate rows to an augmented allocation for any dummy count. In the no-dummy
case the approximate rows must vanish at `none`; all output bases and thresholds use the
same projection and restricted deletion intervals as in the positive-dummy case. -/
theorem exists_augmented_allocation (hn : 0 < n) (hcount : m + d = n * q)
    (M : Fin n → Matroid (Option (Fin m))) (hRank : ∀ i, (M i).eRank = (q : ℕ∞))
    (v : Finset (Fin m) → ℝ) (t : Fin n → ℝ)
    (hJ : ∀ i B, (M i).IsBase B → t i ∈ projectedRestrictedJ v B)
    (row approx : Fin n → Option (Fin m) → ℝ)
    (hpoly : ∀ i, approx i ∈ basisPolytope (M i))
    (hzero : ∀ i, d = 0 → approx i none = 0)
    (hreal : ∀ g, ∑ i, row i (some g) = 1)
    (hdummy : ∑ i, row i none = (d : ℝ))
    (herr : ∀ i, ∑ item, |row i item - approx i item| < 1 / (n : ℝ)) :
    ∃ A : Allocation n (m + d), ∀ i, (bundle A i).card = q ∧
      (bundle A i ∩ dummyLabels m d).card ≤ 1 ∧
      (M i).IsBase (projectLabel (d := d) '' ↑(bundle A i)) ∧
      t i ∈ identicalRestrictedDeletionJ v (bundle A i) := by
  by_cases hd : d = 0
  · subst d
    obtain ⟨A, hA⟩ := exists_real_rounding hn hcount M hRank row approx hpoly
      (fun i => hzero i rfl) hreal herr
    refine ⟨A, fun i => ?_⟩
    have hcap : (bundle A i ∩ dummyLabels m 0).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro a _ ha _
      exact (a.isLt.not_ge ((mem_dummyLabels_iff a).mp (Finset.mem_inter.mp ha).2)).elim
    have hprojection : projectLabel (m := m) (d := 0) = some := funext noDummy_projectLabel
    have hb : (M i).IsBase (projectLabel (d := 0) '' (↑(bundle A i) : Set (Fin (m + 0)))) := by
      rw [hprojection]
      exact (hA i).2
    refine ⟨(hA i).1, hcap, hb, ?_⟩
    rw [← IdenticalOverlapWitnessBridge.overlapJ_projectLabel_eq v (d := 0) _ hcap,
      IdenticalOverlapWitnessBridge.overlapJ_eq_projectedRestrictedJ]
    exact hJ i _ hb
  · exact IdenticalAugmentedRounding.exists_augmented_allocation hn (Nat.pos_of_ne_zero hd)
      hcount M hRank v t hJ row approx hpoly hreal hdummy herr

end FairDivision.BF.Addendum.IdenticalRounding
