import BalancedFairDivision.Addendum.SmallAgentFlag
import BalancedFairDivision.Addendum.SmallAgentHall

/-! Common safe positions and their equivariant probability rows. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallAgentHallMap

open FairDivision SmallAgentFlag SmallAgentHall

open Classical in
noncomputable def safePositions {n m : ℕ} (v : Finset (Fin m) → ℝ)
    (F : Finset (Allocation n m)) : Finset (Fin n) :=
  Finset.univ.filter (fun s => CommonSafe v F s)

open Classical in
noncomputable def safeRow {n m : ℕ} (v : Finset (Fin m) → ℝ)
    (F : Finset (Allocation n m)) (s : Fin n) : ℝ :=
  if s ∈ safePositions v F then ((safePositions v F).card : ℝ)⁻¹ else 0

@[simp] theorem bundle_relabel {n m : ℕ} (p : Equiv.Perm (Fin n)) (A : Allocation n m) (s : Fin n) :
    bundle (relabelAllocation p A) s = bundle A (p.symm s) := by
  ext item
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
  change p (A item) = s ↔ A item = p.symm s
  exact p.eq_symm_apply.symm

@[simp] theorem good_relabel_iff {n m : ℕ} (p : Equiv.Perm (Fin n)) (A : Allocation n m) :
    Good (relabelAllocation p A) ↔ Good A := by
  constructor
  · rintro ⟨hb, hc⟩
    constructor
    · intro s
      simpa only [bundle_relabel p A (p s), Equiv.symm_apply_apply] using hb (p s)
    · intro s
      simpa only [bundle_relabel p A (p s), Equiv.symm_apply_apply] using hc (p s)
  · rintro ⟨hb, hc⟩
    constructor
    · intro s
      simpa only [bundle_relabel p A s] using hb (p.symm s)
    · intro s
      simpa only [bundle_relabel p A s] using hc (p.symm s)

@[simp] theorem oneClose_relabel_iff {n m : ℕ} (p : Equiv.Perm (Fin n))
    (A B : Allocation n m) : OneClose (relabelAllocation p A) (relabelAllocation p B) ↔
      OneClose A B := by
  constructor
  · intro h s
    simpa only [bundle_relabel, Equiv.symm_apply_apply] using h (p s)
  · intro h s
    simpa only [bundle_relabel] using h (p.symm s)

theorem relabel_mem_complex {n m : ℕ} (p : Equiv.Perm (Fin n))
    (F : Finset (Allocation n m)) :
    F.map (relabelAllocation p).toEmbedding ∈ smallAllocationComplex n m ↔
      F ∈ smallAllocationComplex n m := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  constructor
  · rintro ⟨hne, hgood, hclose⟩
    refine ⟨Finset.map_nonempty.mp hne, ?_, ?_⟩
    · intro A hA
      exact (good_relabel_iff p A).1 (hgood _ (Finset.mem_map_of_mem _ hA))
    · intro A hA B hB
      exact (oneClose_relabel_iff p A B).1
        (hclose _ (Finset.mem_map_of_mem _ hA) _ (Finset.mem_map_of_mem _ hB))
  · rintro ⟨hne, hgood, hclose⟩
    refine ⟨Finset.map_nonempty.mpr hne, ?_, ?_⟩
    · intro A hA
      obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
      exact (good_relabel_iff p A').2 (hgood A' hA')
    · intro A hA B hB
      obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
      exact (oneClose_relabel_iff p A' B').2 (hclose A' hA' B' hB')

theorem commonSafe_relabel {n m : ℕ} (p : Equiv.Perm (Fin n))
    (v : Finset (Fin m) → ℝ) (F : Finset (Allocation n m)) (s : Fin n) :
    CommonSafe v (F.map (relabelAllocation p).toEmbedding) (p s) ↔ CommonSafe v F s := by
  constructor
  · intro h A hA other
    have h' := h (relabelAllocation p A) (Finset.mem_map_of_mem _ hA) (p other)
    simpa only [bundle_relabel, Equiv.symm_apply_apply] using h'
  · intro h A hA other
    obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
    simpa only [Equiv.coe_toEmbedding, bundle_relabel, Equiv.symm_apply_apply] using
      h A' hA' (p.symm other)

theorem safePositions_relabel {n m : ℕ} (p : Equiv.Perm (Fin n))
    (v : Finset (Fin m) → ℝ) (F : Finset (Allocation n m)) :
    safePositions v (F.map (relabelAllocation p).toEmbedding) =
      (safePositions v F).map p.toEmbedding := by
  ext s
  obtain ⟨s', rfl⟩ := p.surjective s
  simp [safePositions, commonSafe_relabel]

theorem safeRow_relabel {n m : ℕ} (p : Equiv.Perm (Fin n))
    (v : Finset (Fin m) → ℝ) (F : Finset (Allocation n m)) (s : Fin n) :
    safeRow v (F.map (relabelAllocation p).toEmbedding) (p s) = safeRow v F s := by
  rw [safeRow, safePositions_relabel]
  simp [safeRow]

theorem safeRow_nonneg {n m : ℕ} (v : Finset (Fin m) → ℝ)
    (F : Finset (Allocation n m)) (s : Fin n) : 0 ≤ safeRow v F s := by
  unfold safeRow
  split <;> positivity

theorem safeRow_pos {n m : ℕ} (v : Finset (Fin m) → ℝ)
    (F : Finset (Allocation n m)) (s : Fin n) (hs : 0 < safeRow v F s) : CommonSafe v F s := by
  classical
  unfold safeRow at hs
  split at hs
  · exact (Finset.mem_filter.mp ‹s ∈ safePositions v F›).2
  · exact (lt_irrefl _ hs).elim

theorem safeRow_sum {n m : ℕ} (hn : 0 < n) (v : Finset (Fin m) → ℝ)
    (F : Finset (Allocation n m)) (hF : F ∈ smallAllocationComplex n m) :
    ∑ s, safeRow v F s = 1 := by
  obtain ⟨s, hs⟩ := exists_commonSafe v F hF.1 ⟨0, hn⟩
    (fun A hA B hB s => (hF.2.2 A hA B hB s).1)
  have hne : (safePositions v F).Nonempty := ⟨s, by simp [safePositions, hs]⟩
  have hcast : ((safePositions v F).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hne
  unfold safeRow
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcast

end FairDivision.BF.Addendum.SmallAgentHallMap
