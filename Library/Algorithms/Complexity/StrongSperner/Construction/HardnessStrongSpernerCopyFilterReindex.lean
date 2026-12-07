import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCopyReindex

/-!
# Reindexing zero and one label counts

The sorting and selection lemmas count copies with a given pure output.
Changing from the constructor's `Fin (q+1)` to the paper's `Fin K`
through an equivalence preserves these filter cardinalities and each
rank's numerical value.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A finite-index equivalence preserves the count of indices
satisfying any decidable predicate after reindexing. -/
theorem card_filter_reindex_fin
    {A B : ℕ}
    (e : Fin A ≃ Fin B)
    (predicate : Fin A → Prop)
    [DecidablePred predicate] :
    (Finset.univ.filter
      (fun k : Fin B => predicate (e.symm k))).card =
    (Finset.univ.filter predicate).card := by
  classical
  have hfilter :
      (Finset.univ.filter
        (fun k : Fin B => predicate (e.symm k))) =
      (Finset.univ.filter predicate).map e.toEmbedding := by
    ext k
    constructor
    · intro hk
      have hp : predicate (e.symm k) :=
        (Finset.mem_filter.mp hk).2
      apply Finset.mem_map.mpr
      exact ⟨e.symm k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
        e.apply_symm_apply k⟩
    · intro hk
      obtain ⟨j, hj, hmap⟩ := Finset.mem_map.mp hk
      have hsame : e.symm k = j := by
        rw [← hmap]
        exact e.symm_apply_apply j
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by
        rw [hsame]
        exact (Finset.mem_filter.mp hj).2⟩
  rw [hfilter]
  simp

/-- The paper's copy-index equivalence preserves each numerical
position. -/
theorem paperCopyEquiv_val
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (raw : Fin (paperPurifyGates N M + 1)) :
    ((paperCopyEquiv N M hN hM raw).val) = raw.val :=
  rfl

theorem paperCopyEquiv_symm_val
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (paper : Fin (paperCopyCount N M)) :
    (((paperCopyEquiv N M hN hM).symm paper).val) =
      paper.val :=
  rfl

end FairDivision.FE.Hardness
