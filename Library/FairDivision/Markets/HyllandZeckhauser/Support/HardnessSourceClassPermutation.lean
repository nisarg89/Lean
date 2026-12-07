import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSourceClassPromises
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZPermutationTransport

/-!
# Source-class promises under market reindexing

The four role classes used by the FE recovery argument refer to finite sets
of buyers and goods, so each class is invariant under independent
permutations of those sets. This makes the source promise compatible with a
deterministic serialization of the explicit market.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {A : ℕ}

private def permuteSet (e : Fin A ≃ Fin A)
    (S : Finset (Fin A)) : Finset (Fin A) :=
  S.map e.toEmbedding

private theorem mem_permuteSet_iff (e : Fin A ≃ Fin A)
    (S : Finset (Fin A)) (a : Fin A) :
    a ∈ permuteSet e S ↔ e.symm a ∈ S := by
  exact Finset.mem_map_equiv

private theorem card_permuteSet (e : Fin A ≃ Fin A)
    (S : Finset (Fin A)) :
    (permuteSet e S).card = S.card := by
  simpa only [permuteSet] using (Finset.card_map (s := S) e.toEmbedding)

private theorem nonempty_permuteSet (e : Fin A ≃ Fin A)
    (S : Finset (Fin A)) (hS : S.Nonempty) :
    (permuteSet e S).Nonempty := by
  exact Finset.map_nonempty.mpr hS

/-- The reference-anchor class survives reindexing. -/
theorem sourceReferenceClass_reindex (rows cols : Fin A ≃ Fin A)
    (u : Fin A → Fin A → ℝ) (i : Fin A)
    (h : SourceReferenceClass u i) :
    SourceReferenceClass
      (reindexMarketTable rows.symm cols.symm u) (rows i) := by
  rcases h with ⟨S, G, hi, hrow, hcard⟩
  refine ⟨permuteSet rows S, permuteSet cols G,
    (mem_permuteSet_iff rows S (rows i)).2 (by simpa using hi),
    ?_, ?_⟩
  · intro r hr g
    have hrOld : rows.symm r ∈ S :=
      (mem_permuteSet_iff rows S r).1 hr
    have hval := hrow (rows.symm r) hrOld (cols.symm g)
    simpa [reindexMarketTable, mem_permuteSet_iff] using hval
  · simpa [card_permuteSet] using hcard

/-- The floor-buyer class survives reindexing. -/
theorem sourceClassI_reindex (rows cols : Fin A ≃ Fin A)
    (u : Fin A → Fin A → ℝ) (i : Fin A)
    (h : SourceClassI u i) :
    SourceClassI
      (reindexMarketTable rows.symm cols.symm u) (rows i) := by
  rcases h with ⟨C, Sref, G, L, hi, hrefNonempty,
    hident, hdom, href, hratio, hquarter⟩
  refine ⟨permuteSet rows C, permuteSet rows Sref,
    permuteSet cols G, permuteSet cols L,
    (mem_permuteSet_iff rows C (rows i)).2 (by simpa using hi),
    nonempty_permuteSet rows Sref hrefNonempty,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr g
    have hrOld : rows.symm r ∈ C :=
      (mem_permuteSet_iff rows C r).1 hr
    have hval := hident (rows.symm r) hrOld (cols.symm g)
    simpa [reindexMarketTable] using hval
  · intro g
    have hval := hdom (cols.symm g)
    simpa [reindexMarketTable, mem_permuteSet_iff] using hval
  · intro r hr g
    have hrOld : rows.symm r ∈ Sref :=
      (mem_permuteSet_iff rows Sref r).1 hr
    have hval := href (rows.symm r) hrOld (cols.symm g)
    simpa [reindexMarketTable, mem_permuteSet_iff] using hval
  · simpa [card_permuteSet] using hratio
  · simpa [card_permuteSet] using hquarter

/-- The dominated lower-link class survives reindexing. -/
theorem sourceClassII_reindex (rows cols : Fin A ≃ Fin A)
    (u : Fin A → Fin A → ℝ) (i : Fin A)
    (h : SourceClassII u i) :
    SourceClassII
      (reindexMarketTable rows.symm cols.symm u) (rows i) := by
  rcases h with ⟨b, hdom, hclass⟩
  refine ⟨rows b, ?_, sourceClassI_reindex rows cols u b hclass⟩
  intro g
  simpa [reindexMarketTable] using hdom (cols.symm g)

/-- The upper or wire-buyer class survives reindexing. -/
theorem sourceClassIII_reindex (rows cols : Fin A ≃ Fin A)
    (u : Fin A → Fin A → ℝ) (i : Fin A)
    (h : SourceClassIII u i) :
    SourceClassIII
      (reindexMarketTable rows.symm cols.symm u) (rows i) := by
  rcases h with ⟨C, H, hi, hident, hbound, hratio⟩
  refine ⟨permuteSet rows C, permuteSet cols H,
    (mem_permuteSet_iff rows C (rows i)).2 (by simpa using hi),
    ?_, ?_, ?_⟩
  · intro r hr g
    have hrOld : rows.symm r ∈ C :=
      (mem_permuteSet_iff rows C r).1 hr
    have hval := hident (rows.symm r) hrOld (cols.symm g)
    simpa [reindexMarketTable] using hval
  · intro r hr g
    have hrOld : rows.symm r ∈ C :=
      (mem_permuteSet_iff rows C r).1 hr
    have hval := hbound (rows.symm r) hrOld (cols.symm g)
    simpa [reindexMarketTable, mem_permuteSet_iff] using hval
  · simpa [card_permuteSet] using hratio

/-- The entire source-class coverage promise is independent of market
indexing. -/
theorem sourceClassCovered_reindex (rows cols : Fin A ≃ Fin A)
    (u : Fin A → Fin A → ℝ)
    (h : SourceClassCovered u) :
    SourceClassCovered
      (reindexMarketTable rows.symm cols.symm u) := by
  intro j
  let i := rows.symm j
  have hj : rows i = j := by simp [i]
  rcases h i with href | hfloor | hlower | hupper
  · exact Or.inl (hj ▸ sourceReferenceClass_reindex rows cols u i href)
  · exact Or.inr (Or.inl (hj ▸ sourceClassI_reindex rows cols u i hfloor))
  · exact Or.inr (Or.inr (Or.inl
      (hj ▸ sourceClassII_reindex rows cols u i hlower)))
  · exact Or.inr (Or.inr (Or.inr
      (hj ▸ sourceClassIII_reindex rows cols u i hupper)))

end FairDivision.FE.Hardness
