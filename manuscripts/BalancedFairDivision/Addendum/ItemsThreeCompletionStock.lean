import BalancedFairDivision.Addendum.ItemsThreeModel
import FairDivision.Finite.BundlePartitionAllocation
import Mathlib.Data.Fintype.EquivFin

/-! Fill selected short rows with the remaining real items. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeFiniteCompletion

open ItemsThreeModel

theorem fillRemainingStock {n m : ℕ} (B : Fin n → Finset (Fin m)) (fill : Finset (Fin n))
    (hpair : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hcount : (Finset.univ \ Finset.univ.biUnion B).card = fill.card) :
    ∃ A : Allocation n m,
      (∀ i ∈ fill, ∃ g ∉ B i, bundle A i = insert g (B i)) ∧
      (∀ i ∉ fill, bundle A i = B i) := by
  classical
  let leftover := Finset.univ \ Finset.univ.biUnion B
  have hcard : Fintype.card ↥fill = Fintype.card ↥leftover := by
    simpa only [leftover, Fintype.card_coe] using hcount.symm
  let item := Fintype.equivOfCardEq hcard
  let filled (i : Fin n) := if h : i ∈ fill then insert (item ⟨i, h⟩).val (B i) else B i
  have oldMem (i : Fin n) : B i ⊆ filled i := by
    intro g hg
    by_cases hi : i ∈ fill <;> simp [filled, hi, hg]
  have newMem (i : ↥fill) : (item i).val ∈ filled i.val := by
    simp [filled, i.property]
  have fresh (i : ↥fill) (j : Fin n) : (item i).val ∉ B j := by
    intro h
    exact (Finset.mem_sdiff.mp (item i).property).2
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)
  have classify (i : Fin n) {g : Fin m} (hg : g ∈ filled i) :
      g ∈ B i ∨ ∃ hi : i ∈ fill, (item ⟨i, hi⟩).val = g := by
    by_cases hi : i ∈ fill
    · simp only [filled, dite_eq_left hi, Finset.mem_insert] at hg
      exact hg.elim (fun h => Or.inr ⟨hi, h.symm⟩) Or.inl
    · exact Or.inl (by simpa [filled, hi] using hg)
  have pairwise (i j : Fin n) (hij : i ≠ j) : Disjoint (filled i) (filled j) := by
    rw [Finset.disjoint_left]
    intro g hi hj
    rcases classify i hi with hia | ⟨hif, hia⟩ <;>
      rcases classify j hj with hja | ⟨hjf, hja⟩
    · exact Finset.disjoint_left.mp (hpair i j hij) hia hja
    · exact fresh ⟨j, hjf⟩ i (hja.symm ▸ hia)
    · exact fresh ⟨i, hif⟩ j (hia.symm ▸ hja)
    · exact hij (congrArg Subtype.val (item.injective (Subtype.ext (hia.trans hja.symm))))
  have cover : Finset.univ.biUnion filled = Finset.univ := by
    refine Finset.eq_univ_of_forall ?_
    intro g
    by_cases hg : g ∈ Finset.univ.biUnion B
    · obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp hg
      exact Finset.mem_biUnion.mpr ⟨i, hi, oldMem i hgi⟩
    · let unassigned : ↥leftover := ⟨g, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg⟩⟩
      let i := item.symm unassigned
      have assigned : (item i).val = g := congrArg Subtype.val (item.apply_symm_apply unassigned)
      exact Finset.mem_biUnion.mpr ⟨i.val, Finset.mem_univ _, assigned ▸ newMem i⟩
  obtain ⟨A, hA⟩ := FairDivision.Finite.exists_allocation_of_disjoint_cover filled pairwise cover
  refine ⟨A, ?_, ?_⟩
  · intro i hi
    exact ⟨(item ⟨i, hi⟩).val, fresh ⟨i, hi⟩ i, (hA i).trans (dite_eq_left hi)⟩
  · intro i hi
    exact (hA i).trans (dite_eq_right hi)

theorem comparisonsOfShortResidual {n m q : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (owner : Fin n) (score : Fin n → ℝ) (B C D : Finset (Fin m))
    (hdelete : CanDelete 1 D C) (hres : C \ D = B)
    (hintervals : HasAtMostIntervals 2 B) (hsize : q - 2 ≤ B.card ∧ B.card ≤ q - 1)
    (hown : v owner B = score owner) (hother : ∀ i, v i B ≤ score i) :
    PoolComparisons (q := q) v owner score C := by
  have hvalid : CanDelete 1 D C ∧ HasAtMostIntervals 2 (C \ D) ∧
      q - 2 ≤ (C \ D).card ∧ (C \ D).card ≤ q - 1 := by
    exact ⟨hdelete, by rw [hres]; exact ⟨hintervals, hsize⟩⟩
  refine ⟨fun i => ⟨D, hvalid, ?_⟩, ⟨D, hvalid, ?_⟩⟩
  · exact hres.symm ▸ hother i
  · exact hres.symm ▸ hown.ge

end FairDivision.BF.Addendum.ItemsThreeFiniteCompletion
