import FairDivision.Computation.Optimization.Prices.FairnessResidual

/-!
# Deletion witnesses for comparison extrema

The private-zero convention is realized by deleting nothing. Otherwise a
finite minimum or maximum is attained at an actual item, whose singleton
deletion changes additive utility by exactly that item's value.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem singleton_deletion_sum {m : ℕ}
    (u : Fin m → ℝ) (X : Finset (Fin m))
    (g : Fin m) (hg : g ∈ X) :
    (∑ h ∈ X \ {g}, u h) = (∑ h ∈ X, u h) - u g := by
  rw [Finset.sdiff_singleton_eq_erase]
  have h := Finset.sum_erase_add X u hg
  linarith

private theorem inf_has_deletion {m : ℕ}
    (u : Fin m → ℝ) (X : Finset (Fin m)) (hX : X.Nonempty) :
    ∃ C : Finset (Fin m), CanDeleteOne C X ∧
      (∑ g ∈ X \ C, u g) = (∑ g ∈ X, u g) - X.inf' hX u := by
  obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_inf' hX u
  refine ⟨{g}, ?_, ?_⟩
  · constructor
    · simpa using hg
    · simp
  · rw [heq]
    exact singleton_deletion_sum u X g hg

private theorem sup_has_deletion {m : ℕ}
    (u : Fin m → ℝ) (X : Finset (Fin m)) (hX : X.Nonempty) :
    ∃ G : Finset (Fin m), CanDeleteOne G X ∧
      (∑ g ∈ X \ G, u g) = (∑ g ∈ X, u g) - X.sup' hX u := by
  obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_sup' hX u
  refine ⟨{g}, ?_, ?_⟩
  · constructor
    · simpa using hg
    · simp
  · rw [heq]
    exact singleton_deletion_sum u X g hg

/-- The comparison minimum is achieved by an optional singleton deletion
from the owner bundle. -/
theorem comparisonMin_delete {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℝ) (A : BalancedAllocation n m)
    (owner : Fin n) :
    ∃ C : Finset (Fin m), CanDeleteOne C (bundle A.1 owner) ∧
      (∑ g ∈ (bundle A.1 owner) \ C, u g) =
        (∑ g ∈ bundle A.1 owner, u g) -
          comparisonMin hn hmn u A owner := by
  let X := bundle A.1 owner
  let hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 owner
  obtain ⟨C, hC, hval⟩ := inf_has_deletion u X hX
  by_cases hshort : m % n ≠ 0 ∧ X.card = m / n
  · by_cases hle : X.inf' hX u ≤ 0
    · refine ⟨C, hC, ?_⟩
      simpa [comparisonMin, X, hshort, min_eq_left hle] using hval
    · refine ⟨∅, ?_, ?_⟩
      · simp [CanDeleteOne]
      · simp [comparisonMin, X, hshort,
          min_eq_right (le_of_lt (lt_of_not_ge hle))]
  · refine ⟨C, hC, ?_⟩
    simpa [comparisonMin, X, hshort] using hval

/-- The comparison maximum is achieved by an optional singleton deletion
from the target bundle. -/
theorem comparisonMax_delete {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℝ) (A : BalancedAllocation n m)
    (owner : Fin n) :
    ∃ G : Finset (Fin m), CanDeleteOne G (bundle A.1 owner) ∧
      (∑ g ∈ (bundle A.1 owner) \ G, u g) =
        (∑ g ∈ bundle A.1 owner, u g) -
          comparisonMax hn hmn u A owner := by
  let X := bundle A.1 owner
  let hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 owner
  obtain ⟨G, hG, hval⟩ := sup_has_deletion u X hX
  by_cases hshort : m % n ≠ 0 ∧ X.card = m / n
  · by_cases hge : 0 ≤ X.sup' hX u
    · refine ⟨G, hG, ?_⟩
      simpa [comparisonMax, X, hshort, max_eq_left hge] using hval
    · refine ⟨∅, ?_, ?_⟩
      · simp [CanDeleteOne]
      · simp [comparisonMax, X, hshort,
          max_eq_right (le_of_lt (lt_of_not_ge hge))]
  · refine ⟨G, hG, ?_⟩
    simpa [comparisonMax, X, hshort] using hval

end FairDivision.Optimization
