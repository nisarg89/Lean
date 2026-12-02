import FairDivision.Topology.OrderedIntervalPacking.Spec

/-! Resolve the label quotas of a fixed credit fiber into a packing problem. -/

set_option autoImplicit false

namespace FairDivision.Topology.OrderedIntervalPacking.FixedCredit

open FairDivision.Topology.OrderedIntervalPacking.Spec FairDivision.Topology.FiniteOrderComplex
open scoped BigOperators

theorem exists_fixedCreditSpec {n m columns : ℕ} (label : Fin columns → Fin n)
    (hlabel : ∀ s, 1 ≤ (Finset.univ.filter (fun c => label c = s)).card ∧
      (Finset.univ.filter (fun c => label c = s)).card ≤ 2)
    (short : ℕ) (T : Finset (Fin n)) :
    ∃ problem : PackingSpec columns,
      totalMinimum problem = (∑ s : Fin n, (short - (if s ∈ T then 1 else 0))) ∧
      ∀ x : OrderedColumns m columns,
        ({x} : Finset (OrderedColumns m columns)) ∈ packingComplex m problem ↔
        ∀ s : Fin n, short ≤
          (∑ c, if label c = s then (x.val c).card else 0) + (if s ∈ T then 1 else 0) := by
  classical
  let cols (s : Fin n) := Finset.univ.filter (fun c => label c = s)
  let credit (s : Fin n) : ℕ := if s ∈ T then 1 else 0
  let quota (s : Fin n) := short - credit s
  have card_cases (s : Fin n) : (cols s).card = 1 ∨ (cols s).card = 2 := by
    dsimp [cols]
    have bounds := hlabel s
    omega
  have nonempty (s : Fin n) : (cols s).Nonempty := Finset.card_pos.mp (hlabel s).1
  let first (s : Fin n) := (cols s).min' (nonempty s)
  let last (s : Fin n) := (cols s).max' (nonempty s)
  have first_mem (s : Fin n) : first s ∈ cols s := Finset.min'_mem _ _
  have last_mem (s : Fin n) : last s ∈ cols s := Finset.max'_mem _ _
  have mem_iff {s : Fin n} {c : Fin columns} : c ∈ cols s ↔ label c = s := by
    simp [cols]
  have first_label (s : Fin n) : label (first s) = s := mem_iff.mp (first_mem s)
  have last_label (s : Fin n) : label (last s) = s := mem_iff.mp (last_mem s)
  have single (s : Fin n) (size : (cols s).card = 1) : cols s = {first s} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (first_mem s)
    · simp [size]
  have different (s : Fin n) (size : (cols s).card = 2) : first s ≠ last s := by
    intro equal
    have included : cols s ⊆ {first s} := by
      intro c hc
      have lower : first s ≤ c := Finset.min'_le _ _ hc
      have upper : c ≤ last s := Finset.le_max' _ _ hc
      exact Finset.mem_singleton.mpr (le_antisymm (equal.symm ▸ upper) lower)
    have small := Finset.card_le_card included
    simpa [size] using small
  have double (s : Fin n) (size : (cols s).card = 2) : cols s = {first s, last s} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      rcases Finset.mem_insert.mp hc with h | h
      · exact h ▸ first_mem s
      · exact (Finset.mem_singleton.mp h) ▸ last_mem s
    · simp [size, different s size]
  let doubled := Finset.univ.filter (fun s : Fin n => (cols s).card = 2)
  let pair (s : Fin n) : Fin columns × Fin columns := (first s, last s)
  have pair_injective : Function.Injective pair := by
    intro s t eq
    simpa [pair, first_label] using congrArg (fun p : Fin columns × Fin columns => label p.1) eq
  have pair_label {s : Fin n} {c : Fin columns}
      (mem : c ∈ ({(pair s).1, (pair s).2} : Finset (Fin columns))) : label c = s := by
    rcases Finset.mem_insert.mp mem with h | h
    · exact h ▸ first_label s
    · exact (Finset.mem_singleton.mp h) ▸ last_label s
  let minimum (c : Fin columns) : ℕ :=
    if (cols (label c)).card = 1 then quota (label c) else 0
  let problem : PackingSpec columns :=
    { minimum := minimum
      pairs := doubled.image pair
      quota := fun p => quota (label p.1)
      nondegenerate := by
        intro p hp
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        exact different s (Finset.mem_filter.mp hs).2
      disjoint := by
        intro p hp q hq distinct
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
        refine Finset.disjoint_left.mpr fun c hs ht => distinct ?_
        exact congrArg pair ((pair_label hs).symm.trans (pair_label ht))
      min_zero := by
        intro p hp
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        have size : (cols s).card = 2 := (Finset.mem_filter.mp hs).2
        simp [minimum, pair, first_label, last_label, size] }
  have single_sum :
      (∑ c, minimum c) = ∑ s : Fin n, if (cols s).card = 1 then quota s else 0 := by
    rw [← Finset.sum_fiberwise Finset.univ label minimum]
    apply Finset.sum_congr rfl
    intro s _
    change (∑ c ∈ cols s, minimum c) = _
    by_cases hs : (cols s).card = 1
    · rw [if_pos hs, single s hs, Finset.sum_singleton]
      simp [minimum, first_label, hs]
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro c hc
      simp [minimum, mem_iff.mp hc, hs]
  have double_sum :
      (∑ p ∈ doubled.image pair, quota (label p.1)) =
        ∑ s : Fin n, if (cols s).card = 2 then quota s else 0 := by
    rw [Finset.sum_image (fun _ _ _ _ eq => pair_injective eq)]
    simp [doubled, pair, first_label, Finset.sum_filter]
  have total : totalMinimum problem = ∑ s, quota s := by
    change (∑ c, minimum c) + (∑ p ∈ doubled.image pair, quota (label p.1)) = _
    rw [single_sum, double_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rcases card_cases s with hs | hs <;> simp [hs]
  refine ⟨problem, total, fun x => ?_⟩
  have row_sum (s : Fin n) :
      (∑ c, if label c = s then (x.val c).card else 0) = ∑ c ∈ cols s, (x.val c).card := by
    simp [cols, Finset.sum_filter]
  constructor
  · rintro ⟨_, fit⟩ s
    obtain ⟨meet_single, meet_double⟩ := fit x (Finset.mem_singleton_self _)
    rw [row_sum]
    rcases card_cases s with hs | hs
    · rw [single s hs, Finset.sum_singleton]
      have h := meet_single (first s)
      change minimum (first s) ≤ (x.val (first s)).card at h
      simp only [minimum, first_label, hs, if_true] at h
      change short ≤ _ + credit s
      change short - credit s ≤ _ at h
      omega
    · rw [double s hs, Finset.sum_pair (different s hs)]
      have hpair : pair s ∈ problem.pairs :=
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
      have h := meet_double (pair s) hpair
      change quota (label (first s)) ≤ (x.val (first s)).card + (x.val (last s)).card at h
      rw [first_label] at h
      change short ≤ _ + credit s
      change short - credit s ≤ _ at h
      omega
  · intro fit
    refine ⟨⟨Finset.singleton_nonempty _, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact Or.inl le_rfl
    · intro w hw
      have equal := Finset.mem_singleton.mp hw
      subst w
      constructor
      · intro c
        change minimum c ≤ (x.val c).card
        by_cases hs : (cols (label c)).card = 1
        · have only : cols (label c) = {c} := by
            apply Eq.symm
            apply Finset.eq_of_subset_of_card_le
            · exact Finset.singleton_subset_iff.mpr (mem_iff.mpr rfl)
            · simp [hs]
          have h := fit (label c)
          rw [row_sum, only, Finset.sum_singleton] at h
          change short ≤ _ + credit (label c) at h
          rw [show minimum c = quota (label c) by simp [minimum, hs]]
          change short - credit (label c) ≤ _
          omega
        · simp [minimum, hs]
      · intro p hp
        change p ∈ doubled.image pair at hp
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        have hsize : (cols s).card = 2 := (Finset.mem_filter.mp hs).2
        have h := fit s
        rw [row_sum, double s hsize, Finset.sum_pair (different s hsize)] at h
        change short ≤ _ + credit s at h
        change quota (label (first s)) ≤ (x.val (first s)).card + (x.val (last s)).card
        rw [first_label]
        change short - credit s ≤ _
        omega

end FairDivision.Topology.OrderedIntervalPacking.FixedCredit
