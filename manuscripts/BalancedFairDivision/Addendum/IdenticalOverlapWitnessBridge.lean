import BalancedFairDivision.Addendum.IdenticalAugmentedRounding
import BalancedFairDivision.Addendum.IdenticalOverlapFiber

/-! Transport the option-ground deletion intervals to the actual augmented allocation. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalOverlapWitnessBridge

open Recording IdenticalOverlapFiber
open IdenticalAugmentedRounding (projectLabel projectedRestrictedJ)
open BalancedFairDivision.Addendum.IdenticalDummyBasisLift (dummyProjection)
open BalancedFairDivision.Addendum.IdenticalHeadlineEndpointDelete

private theorem itemInterval_ordConnected (m a b : ℕ) :
    (itemInterval m a b : Set (Fin m)).OrdConnected := by
  constructor
  intro x hx y hy z hz
  simp only [Finset.mem_coe, itemInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  exact ⟨Nat.le_trans hx.1 hz.1, Nat.lt_of_le_of_lt hz.2 hy.2⟩

private theorem ordConnected_eq_itemInterval {m : ℕ} {S : Set (Fin m)}
    (hS : S.OrdConnected) : ∃ ab : ℕ × ℕ, S = itemInterval m ab.1 ab.2 := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S id (Set.toFinite S) hne
    obtain ⟨b, hb, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
    refine ⟨(a.val, b.val + 1), ?_⟩
    ext z
    simp only [Finset.mem_coe, itemInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hz => ⟨hmin z hz, Nat.lt_succ_of_le (hmax z hz)⟩,
      fun hz => hS.out ha hb ⟨hz.1, Nat.le_of_lt_succ hz.2⟩⟩
  · refine ⟨(0, 0), ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    ext z
    simp [itemInterval]

/-- The geometric and query formulations describe exactly the same real bundles. -/
theorem twoBlocks_iff_hasAtMostIntervals {m : ℕ} (B : Finset (Fin m)) :
    TwoBlocks (B : Set (Fin m)) ↔ HasAtMostIntervals 2 B := by
  classical
  constructor
  · rintro ⟨S, T, h, hS, hT⟩
    obtain ⟨a, rfl⟩ := ordConnected_eq_itemInterval hS
    obtain ⟨b, rfl⟩ := ordConnected_eq_itemInterval hT
    refine ⟨{a, b}, Finset.card_le_two, Finset.coe_injective ?_⟩
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.coe_union] using h
  · rintro ⟨I, hI, rfl⟩
    have hc : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
    rcases hc with hc | hc | hc
    · obtain rfl := Finset.card_eq_zero.mp hc
      exact ⟨∅, ∅, by simp, inferInstance, inferInstance⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨_, ∅, by simp, itemInterval_ordConnected m a.1 a.2, inferInstance⟩
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
      exact ⟨_, _, by simp, itemInterval_ordConnected m a.1 a.2,
        itemInterval_ordConnected m b.1 b.2⟩

private theorem some_image_ordConnected {m : ℕ} {S : Set (Fin m)} (hS : S.OrdConnected) :
    ((fun i : Fin m => (i : WithBot (Fin m))) '' S).OrdConnected := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨haz, hzb⟩
  cases z with
  | bot => exact (not_le_of_gt (WithBot.bot_lt_coe a) haz).elim
  | coe i =>
    exact ⟨i, hS.out ha hb ⟨WithBot.coe_le_coe.mp haz, WithBot.coe_le_coe.mp hzb⟩, rfl⟩

private theorem some_preimage_ordConnected {m : ℕ} {S : Set (WithBot (Fin m))}
    (hS : S.OrdConnected) : (Option.some ⁻¹' S : Set (Fin m)).OrdConnected := by
  constructor
  intro a ha b hb z hz
  exact hS.out ha hb ⟨WithBot.coe_le_coe.mpr hz.1, WithBot.coe_le_coe.mpr hz.2⟩

theorem augmentedTwoBlocks_iff_real {m : ℕ} (S : Set (Option (Fin m))) :
    augmentedTwoBlocks S ↔ TwoBlocks (Option.some ⁻¹' S) := by
  change @TwoBlocks (WithBot (Fin m)) inferInstance (S \ {none}) ↔ _
  constructor
  · rintro ⟨A, B, h, hA, hB⟩
    refine ⟨Option.some ⁻¹' A, Option.some ⁻¹' B, ?_, some_preimage_ordConnected hA,
      some_preimage_ordConnected hB⟩
    change (S \ {none} : Set (Option (Fin m))) = A ∪ B at h
    ext g
    have hp := Set.ext_iff.mp h (some g)
    change some g ∈ S ↔ some g ∈ A ∪ B
    exact ⟨fun hg => hp.mp ⟨hg, by simp⟩, fun hg => (hp.mpr hg).1⟩
  · rintro ⟨A, B, h, hA, hB⟩
    have himage : Option.some '' (Option.some ⁻¹' S) = S \ {none} := by
      ext i
      cases i <;> simp
    exact ⟨Option.some '' A, Option.some '' B,
      himage.symm.trans ((congrArg (Set.image Option.some) h).trans (Set.image_union _ _ _)),
      some_image_ordConnected hA,
      some_image_ordConnected hB⟩

private theorem projectLabel_eq_some {m d : ℕ} (z : Fin (m + d)) (g : Fin m) :
    projectLabel z = some g ↔ z = realEmbedding m d g := by
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := m) (n := d)).surjective z
  cases z with
  | inl i =>
    simp [projectLabel, dummyProjection, realEmbedding, finSumFinEquiv_apply_left]
  | inr i =>
    have hne : finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin d) ≠ realEmbedding m d g := by
      change finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin d) ≠ finSumFinEquiv (Sum.inl g)
      intro h
      have he : (Sum.inr i : Fin m ⊕ Fin d) = Sum.inl g := finSumFinEquiv.injective h
      cases he
    have hp : projectLabel (finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin d)) = none := by
      simp [projectLabel, dummyProjection]
    rw [hp]
    exact ⟨by simp, fun h => (hne h).elim⟩

private theorem projectLabel_none_mem_dummy {m d : ℕ} {z : Fin (m + d)}
    (hz : projectLabel z = (none : Option (Fin m))) : z ∈ dummyLabels m d := by
  apply (mem_dummyLabels_iff _).mpr
  by_contra! h
  let g : Fin m := ⟨z.val, h⟩
  have he : z = realEmbedding m d g := Fin.ext rfl
  rw [(projectLabel_eq_some z g).mpr he] at hz
  contradiction

private theorem projectLabel_injOn {m d : ℕ} {B : Finset (Fin (m + d))}
    (hcap : (B ∩ dummyLabels m d).card ≤ 1) :
    Set.InjOn projectLabel (B : Set (Fin (m + d))) := by
  intro x hx y hy hxy
  cases hx' : projectLabel x with
  | none =>
    have hy' : projectLabel y = (none : Option (Fin m)) := hxy.symm.trans hx'
    exact (Finset.card_le_one.mp hcap) x
      (Finset.mem_inter.mpr ⟨hx, projectLabel_none_mem_dummy hx'⟩) y
      (Finset.mem_inter.mpr ⟨hy, projectLabel_none_mem_dummy hy'⟩)
  | some g =>
    exact ((projectLabel_eq_some x g).mp hx').trans
      ((projectLabel_eq_some y g).mp (hxy.symm.trans hx')).symm

private theorem realPart_image {m d : ℕ} (C : Set (Fin (m + d))) :
    (Option.some ⁻¹' (projectLabel '' C) : Set (Fin m)) =
      (realPart (Set.toFinite C).toFinset : Set (Fin m)) := by
  unfold Recording.realPart
  ext g
  simp only [Set.mem_preimage, Set.mem_image, projectLabel_eq_some, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
  simp

private theorem deletion_image {m d : ℕ} {B : Finset (Fin (m + d))}
    (hcap : (B ∩ dummyLabels m d).card ≤ 1) {e : Fin (m + d)} (he : e ∈ B) :
    projectLabel '' ((B : Set (Fin (m + d))) \ {e}) =
      (projectLabel '' (B : Set (Fin (m + d)))) \ {projectLabel e} := by
  rw [(projectLabel_injOn hcap).image_sdiff_subset (Set.singleton_subset_iff.mpr he),
    Set.image_singleton]

private theorem good_image {m d : ℕ} (C : Set (Fin (m + d))) :
    augmentedTwoBlocks (projectLabel '' C) ↔ identicalDeletionAdmissible (m := m) (d := d) C := by
  rw [augmentedTwoBlocks_iff_real, realPart_image, twoBlocks_iff_hasAtMostIntervals]
  rfl

private noncomputable def projectedRealPart {m : ℕ} (C : Set (Option (Fin m))) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun g => some g ∈ C)

/-- The option-ground interval is exactly the interval used by rounding, with the same valuation. -/
theorem overlapJ_eq_projectedRestrictedJ {m : ℕ} (v : Finset (Fin m) → ℝ)
    (S : Set (Option (Fin m))) :
    overlapJ (fun T => v (Set.toFinite T).toFinset) S = projectedRestrictedJ v S := by
  classical
  have hfin (C : Set (Option (Fin m))) :
      (Set.toFinite (Option.some ⁻¹' C)).toFinset = projectedRealPart C := by
    unfold projectedRealPart
    ext g
    simp
  let V := {r : ℝ | ∃ C : Set (Option (Fin m)),
    (∃ e ∈ S, C = S \ {e} ∧ augmentedTwoBlocks C) ∧
      v (Set.toFinite (Option.some ⁻¹' C)).toFinset = r}
  let W := {r : ℝ | ∃ C : Set (Option (Fin m)),
    (∃ e ∈ S, C = S \ {e} ∧ HasAtMostIntervals 2 (projectedRealPart C)) ∧
      v (projectedRealPart C) = r}
  change Set.Icc (sInf V) (sSup V) = Set.Icc (sInf W) (sSup W)
  have hgood (C : Set (Option (Fin m))) : augmentedTwoBlocks C ↔
      HasAtMostIntervals 2 (projectedRealPart C) := by
    rw [augmentedTwoBlocks_iff_real, ← hfin, ← twoBlocks_iff_hasAtMostIntervals,
      Set.Finite.coe_toFinset]
  have heq : V = W := by
    ext r
    simp only [V, W, Set.mem_ofPred_eq, hgood, hfin]
  rw [heq]

/-- Collapsing dummy labels preserves the restricted interval when the base contains at most one. -/
theorem overlapJ_projectLabel_eq {m d : ℕ} (v : Finset (Fin m) → ℝ)
    (B : Finset (Fin (m + d))) (hcap : (B ∩ dummyLabels m d).card ≤ 1) :
    overlapJ (fun T => v (Set.toFinite T).toFinset) (projectLabel '' (B : Set (Fin (m + d)))) =
      identicalRestrictedDeletionJ v B := by
  classical
  let S := projectLabel '' (B : Set (Fin (m + d)))
  let score₁ (C : Set (Option (Fin m))) := v (Set.toFinite (Option.some ⁻¹' C)).toFinset
  let score₂ (C : Set (Fin (m + d))) := v (realPart (Set.toFinite C).toFinset)
  let V := score₁ '' {C | ∃ e ∈ S, C = S \ {e} ∧ augmentedTwoBlocks C}
  let W := score₂ '' identicalDeletionCandidates B
  change Set.Icc (sInf V) (sSup V) = Set.Icc (sInf W) (sSup W)
  have hscore (C : Set (Fin (m + d))) : score₁ (projectLabel '' C) = score₂ C := by
    apply congrArg v
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, realPart_image]
  have h : V = W := by
    ext r
    constructor
    · rintro ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl, hg⟩, rfl⟩
      have hi := deletion_image hcap he
      exact ⟨_, ⟨e, he, rfl, (good_image _).mp (hi.symm ▸ hg)⟩,
        (hscore _).symm.trans (congrArg score₁ hi)⟩
    · rintro ⟨_, ⟨e, he, rfl, hg⟩, rfl⟩
      have hi := deletion_image hcap he
      exact ⟨_, ⟨projectLabel e, ⟨e, he, rfl⟩, hi, (good_image _).mpr hg⟩, hscore _⟩
  rw [h]

/-- A nonempty augmented base with two real blocks has a genuine admissible deletion. -/
theorem identicalDeletionCandidates_nonempty_of_projected {m d : ℕ}
    (B : Finset (Fin (m + d))) (hne : B.Nonempty) (hcap : (B ∩ dummyLabels m d).card ≤ 1)
    (hgood : augmentedTwoBlocks (projectLabel '' (B : Set (Fin (m + d))))) :
    (identicalDeletionCandidates (m := m) (d := d) B).Nonempty := by
  let S := projectLabel '' (B : Set (Fin (m + d)))
  have hS : S.Nonempty := (Finset.coe_nonempty.mpr hne).image projectLabel
  have hex : ∃ e ∈ S, augmentedTwoBlocks (S \ {e}) := by
    by_cases h : none ∈ S
    · refine ⟨none, h, ?_⟩
      have he : (Option.some ⁻¹' (S \ {none}) : Set (Fin m)) = Option.some ⁻¹' S := by
        ext g
        simp
      rw [augmentedTwoBlocks_iff_real, he]
      exact (augmentedTwoBlocks_iff_real S).mp hgood
    · exact @endpoint_realTwoBlocks (WithBot (Fin m)) inferInstance inferInstance ⊥ S h hS hgood
  obtain ⟨_, ⟨e, he, rfl⟩, hgood'⟩ := hex
  refine ⟨_, e, he, rfl, (good_image _).mp ?_⟩
  rw [deletion_image hcap he]
  exact hgood'

/-- The rounding output's projected two-block bases and common threshold suffice for the query. -/
theorem restrictedWitnessFeasible_common_of_projected_overlapJ {n m d : ℕ}
    (A : Allocation n (m + d)) (v : Finset (Fin m) → ℝ) (t : ℝ)
    (hCount : m + d = n * upperSize n m) (hq : 0 < upperSize n m) (hd : d < n)
    (hSize : ∀ i : Fin n, (bundle A i).card = upperSize n m ∧
      (bundle A i ∩ dummyLabels m d).card ≤ 1)
    (hBlocks : ∀ i : Fin n, augmentedTwoBlocks (projectLabel '' (bundle A i : Set (Fin (m + d)))))
    (hCommon : ∀ i : Fin n, t ∈ overlapJ (fun T => v (Set.toFinite T).toFinset)
      (projectLabel '' (bundle A i : Set (Fin (m + d))))) :
    RestrictedWitnessFeasible 2 1 (fun _ : Fin n => v) := by
  apply restrictedWitnessFeasible_common_of_augmented_deletion_intervals A v t hCount hq hd hSize
  · intro i
    rw [bundle_actualRealAllocation]
    have hi := (good_image _).mp (hBlocks i)
    unfold identicalDeletionAdmissible at hi
    simpa [Set.toFinite_toFinset] using hi
  · intro i
    exact identicalDeletionCandidates_nonempty_of_projected _
      (Finset.card_pos.mp ((hSize i).1.symm ▸ hq)) (hSize i).2 (hBlocks i)
  · intro i
    rw [← overlapJ_projectLabel_eq v _ (hSize i).2]
    exact hCommon i


end FairDivision.BF.Addendum.IdenticalOverlapWitnessBridge
