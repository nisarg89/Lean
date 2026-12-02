import BalancedFairDivision.Addendum.SmallThreeRoundingMasks
import BalancedFairDivision.Addendum.SmallAgentFlag

/-! Encode the whole and partially owned items of a three-agent rounding face. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open FairDivision SmallAgentFlag SmallThreeGridModel SmallThreeRoundingWeights

/-- Choose once from each nonempty mask, so the owner of a whole item is fixed. -/
noncomputable def wholeOwner {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (g : Fin m) : Fin 3 := (hcover g).choose

theorem wholeOwner_allowed {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (g : Fin m) :
    wholeOwner hcover g ∈ allowedAt hm F g := (hcover g).choose_spec

theorem wholeOwner_unique {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) {g : Fin m}
    (hg : g ∉ partialItems hm F) {s : Fin 3} (hs : s ∈ allowedAt hm F g) :
    s = wholeOwner hcover g := by
  have hcard : (allowedAt hm F g).card ≤ 1 := by
    have hlt : ¬ 2 ≤ (allowedAt hm F g).card := by simpa [partialItems] using hg
    omega
  exact Finset.card_le_one_iff.mp hcard hs (wholeOwner_allowed hcover g)

noncomputable def frozenCore {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (s : Fin 3) : Finset (Fin m) :=
  (Finset.univ \ partialItems hm F).filter (fun g => wholeOwner hcover g = s)

/-- The actual item underlying a classifier variable. -/
noncomputable def partialEmbedding {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    Fin (partialItems hm F).card ↪ Fin m :=
  (partialItems hm F).equivFin.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

theorem partialEmbedding_mem {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (i : Fin (partialItems hm F).card) : partialEmbedding hm F i ∈ partialItems hm F :=
  ((partialItems hm F).equivFin.symm i).property

theorem exists_partialEmbedding {m : ℕ} {hm : 0 < m} {F : GridFace m} {g : Fin m}
    (hg : g ∈ partialItems hm F) : ∃ i, partialEmbedding hm F i = g :=
  ⟨(partialItems hm F).equivFin ⟨g, hg⟩,
    congrArg Subtype.val ((partialItems hm F).equivFin.symm_apply_apply ⟨g, hg⟩)⟩

/-- Complete a word of partial owners by assigning the remaining items to their fixed owner. -/
noncomputable def liftOwners {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) :
    (Fin (partialItems hm F).card → Fin 3) ↪ Allocation 3 m where
  toFun a g := if hg : g ∈ partialItems hm F then a ((partialItems hm F).equivFin ⟨g, hg⟩)
    else wholeOwner hcover g
  inj' := by
    intro a b h
    funext i
    have hg := partialEmbedding_mem hm F i
    have heq := congrFun h (partialEmbedding hm F i)
    change (if h : partialEmbedding hm F i ∈ partialItems hm F then
        a ((partialItems hm F).equivFin ⟨_, h⟩) else wholeOwner hcover _) =
      (if h : partialEmbedding hm F i ∈ partialItems hm F then
        b ((partialItems hm F).equivFin ⟨_, h⟩) else wholeOwner hcover _) at heq
    rw [dif_pos hg, dif_pos hg] at heq
    have hi : (partialItems hm F).equivFin ⟨partialEmbedding hm F i, hg⟩ = i :=
      (partialItems hm F).equivFin.apply_symm_apply i
    simpa only [hi] using heq

/-- Reading a partial item after the lift retrieves its original label. -/
@[simp] theorem liftOwners_partial {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty)
    (a : Fin (partialItems hm F).card → Fin 3) (i : Fin (partialItems hm F).card) :
    liftOwners hcover a (partialEmbedding hm F i) = a i := by
  change (if h : partialEmbedding hm F i ∈ partialItems hm F then
      a ((partialItems hm F).equivFin ⟨_, h⟩) else wholeOwner hcover _) = _
  rw [dif_pos (partialEmbedding_mem hm F i)]
  exact congrArg a ((partialItems hm F).equivFin.apply_symm_apply i)

theorem liftOwners_whole {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty)
    (a : Fin (partialItems hm F).card → Fin 3) {g : Fin m} (hg : g ∉ partialItems hm F) :
    liftOwners hcover a g = wholeOwner hcover g := by
  change (if h : g ∈ partialItems hm F then
      a ((partialItems hm F).equivFin ⟨g, h⟩) else wholeOwner hcover g) = _
  rw [dif_neg hg]

theorem rounds_lift_surjective {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty)
    {A : Allocation 3 m} (hA : RoundsFace hm F A) : ∃ a, liftOwners hcover a = A := by
  refine ⟨fun i => A (partialEmbedding hm F i), ?_⟩
  funext g
  by_cases hg : g ∈ partialItems hm F
  · obtain ⟨i, rfl⟩ := exists_partialEmbedding hg
    exact liftOwners_partial hcover _ i
  · rw [liftOwners_whole hcover _ hg]
    exact (wholeOwner_unique hcover hg (hA.2 g)).symm

theorem lift_allowed_iff {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty)
    (a : Fin (partialItems hm F).card → Fin 3) :
    (∀ g, liftOwners hcover a g ∈ allowedAt hm F g) ↔
      ∀ i, a i ∈ allowedAt hm F (partialEmbedding hm F i) := by
  constructor
  · intro h i
    simpa only [liftOwners_partial] using h (partialEmbedding hm F i)
  · intro h g
    by_cases hg : g ∈ partialItems hm F
    · obtain ⟨i, rfl⟩ := exists_partialEmbedding hg
      simpa only [liftOwners_partial] using h i
    · rw [liftOwners_whole hcover _ hg]
      exact wholeOwner_allowed hcover g

private theorem mem_bundle_iff {n m : ℕ} (A : Allocation n m) (s : Fin n) (g : Fin m) :
    g ∈ bundle A s ↔ A g = s := by simp [bundle]

theorem lift_bundle_card {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty)
    (a : Fin (partialItems hm F).card → Fin 3) (s : Fin 3) :
    (bundle (liftOwners hcover a) s).card = (frozenCore hcover s).card +
      (Finset.univ.filter fun i => a i = s).card := by
  let P := (Finset.univ.filter fun i => a i = s).map (partialEmbedding hm F)
  have hd : Disjoint (frozenCore hcover s) P := by
    apply Finset.disjoint_left.2
    intro g hg hP
    have hf := ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2)
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hP
    exact hf (partialEmbedding_mem hm F i)
  have heq : bundle (liftOwners hcover a) s = frozenCore hcover s ∪ P := by
    ext g
    rw [mem_bundle_iff, Finset.mem_union]
    by_cases hg : g ∈ partialItems hm F
    · obtain ⟨i, rfl⟩ := exists_partialEmbedding hg
      simp only [liftOwners_partial, frozenCore, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, partialEmbedding_mem, not_true_eq_false, and_false, false_and, false_or]
      change a i = s ↔ partialEmbedding hm F i ∈
        (Finset.univ.filter fun i => a i = s).map (partialEmbedding hm F)
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hi => ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hji⟩
        rwa [(partialEmbedding hm F).injective hji] at hj
    · have hn : g ∉ P := by
        intro h
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
        exact hg (partialEmbedding_mem hm F i)
      simp [liftOwners_whole hcover a hg, frozenCore, hg, hn]
  rw [heq, Finset.card_union_of_disjoint hd]
  simp [P]

theorem lift_bundle_sdiff_card {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty)
    (a b : Fin (partialItems hm F).card → Fin 3) (s : Fin 3) :
    (bundle (liftOwners hcover a) s \ bundle (liftOwners hcover b) s).card =
      (Finset.univ.filter fun i => a i = s ∧ b i ≠ s).card := by
  let P := (Finset.univ.filter fun i => a i = s ∧ b i ≠ s).map (partialEmbedding hm F)
  have heq : bundle (liftOwners hcover a) s \ bundle (liftOwners hcover b) s = P := by
    ext g
    simp only [Finset.mem_sdiff, mem_bundle_iff]
    by_cases hg : g ∈ partialItems hm F
    · obtain ⟨i, rfl⟩ := exists_partialEmbedding hg
      simp only [liftOwners_partial]
      change (a i = s ∧ b i ≠ s) ↔ partialEmbedding hm F i ∈
        (Finset.univ.filter fun i => a i = s ∧ b i ≠ s).map (partialEmbedding hm F)
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hi => ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hji⟩
        rwa [(partialEmbedding hm F).injective hji] at hj
    · have hn : g ∉ P := by
        intro h
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
        exact hg (partialEmbedding_mem hm F i)
      simp [liftOwners_whole hcover a hg, liftOwners_whole hcover b hg, hn]
  rw [heq]
  simp [P]

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
