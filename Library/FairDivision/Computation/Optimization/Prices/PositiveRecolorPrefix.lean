import FairDivision.Computation.Optimization.Prefixes.ColoredPrefixEnvelope
import FairDivision.Computation.Optimization.Prefixes.DisjointPrefixEnvelope
import FairDivision.Computation.Optimization.Prefixes.CopySidePrefix
import FairDivision.Computation.Optimization.Convexity.SelectedCopyPrefix

/-!
# Positive-price prefix improvement under pair recoloring

The two original bundles select disjoint sides of one agent's copy
list. The two recolored bundles split each adjacent ordered pair.
The combined prefix envelope lies between these two selections.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Every agent's two positive-price prefix values weakly increase
under the sorted-pair recoloring. -/
theorem positivePrefix_envelope {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n)
    (hPairs : ∀ q ∈ (consecutivePairing (positiveCopyList A B p i)).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ) :
    prefixBest p (bundle A i) k + prefixBest p (bundle B i) k ≤
        finitePrefixBest (itemCopyPrice p)
          (positiveItemCopies A B p i) (2 * k) ∧
      finitePrefixBest (itemCopyPrice p)
          (positiveItemCopies A B p i) (2 * k) ≤
        prefixBest p (bundle (firstRecoloring A B C) i) k +
          prefixBest p (bundle (secondRecoloring A B C) i) k := by
  classical
  let l := positiveCopyList A B p i
  have hlset : l.toFinset = positiveItemCopies A B p i := by
    ext x
    simpa [l, positiveCopyList] using
      (mem_descendingList (itemCopyPrice p)
        (positiveItemCopies A B p i) x)
  have hlnodup : l.Nodup :=
    descendingList_nodup (itemCopyPrice p) (positiveItemCopies A B p i)
  have hlorder : l.Pairwise
      (fun x y => itemCopyPrice p x ≥ itemCopyPrice p y) :=
    positiveCopyList_pairwise A B p i
  have hlnonneg : ∀ x ∈ l, 0 ≤ itemCopyPrice p x := by
    intro x hx
    have hx' : x ∈ positiveItemCopies A B p i :=
      (mem_descendingList (itemCopyPrice p)
        (positiveItemCopies A B p i) x).mp hx
    exact le_of_lt ((mem_positiveItemCopies A B p i x).mp hx').2
  have hlpair : ∀ q ∈ (consecutivePairing l).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    intro q hq
    exact hPairs q hq
  have hcolored := colored_prefixes_ge_combined
    (itemCopyPrice p) l hlnodup hlorder hlnonneg C hlpair k
  rw [hlset] at hcolored
  have hdisj := disjoint_prefixBest_add_le_union
    (itemCopyPrice p)
    (positiveSideCopies A p i false)
    (positiveSideCopies B p i true)
    (positiveSideCopies_disjoint A B p i) k
  constructor
  · calc
      prefixBest p (bundle A i) k + prefixBest p (bundle B i) k =
          finitePrefixBest (itemCopyPrice p) (positiveSideCopies A p i false) k +
            finitePrefixBest (itemCopyPrice p) (positiveSideCopies B p i true) k := by
        rw [prefixBest_eq_positiveSideCopies A p i false k,
          prefixBest_eq_positiveSideCopies B p i true k]
      _ ≤ finitePrefixBest (itemCopyPrice p)
            (positiveItemCopies A B p i) (2 * k) := by
        rw [positiveItemCopies_eq_sides]
        exact hdisj
  · exact hcolored.trans
      (add_le_add (selectedPositivePrefix_le_first A B p C hC i k)
        (unselectedPositivePrefix_le_second A B p C hC i k))

/-- The two recolored positive-price prefixes dominate the original
pair of prefixes. -/
theorem positivePrefix_le_recolored {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n)
    (hPairs : ∀ q ∈ (consecutivePairing (positiveCopyList A B p i)).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ) :
    prefixBest p (bundle A i) k + prefixBest p (bundle B i) k ≤
      prefixBest p (bundle (firstRecoloring A B C) i) k +
        prefixBest p (bundle (secondRecoloring A B C) i) k := by
  obtain ⟨hleft, hright⟩ :=
    positivePrefix_envelope A B p C hC i hPairs k
  exact hleft.trans hright

end FairDivision.Optimization
