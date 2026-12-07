import FairDivision.Finite.ExactFairness.OrderedSubsetSum
import Mathlib.Data.List.Pairwise

/-!
# Price scores along a descending list

A pairwise descending list becomes an antitone function on its finite
index set. The finite-ordinal majorization lemma then bounds the sum
of any subset of its entries by an initial segment.
-/

set_option autoImplicit false

namespace FairDivision

/-- A descending list gives an antitone sequence indexed by position. -/
theorem pairwise_score_antitone {α : Type*}
    (l : List α) (u : α → ℝ)
    (horder : l.Pairwise (fun x y => u x ≥ u y)) :
    Antitone (fun j : Fin l.length => u (l.get j)) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with heq | hlt
  · subst j
    exact le_rfl
  · exact horder.rel_get_of_lt hlt

/-- Every entry score in a list is nonnegative if the listed
vertices all have nonnegative score. -/
theorem list_score_nonneg {α : Type*}
    (l : List α) (u : α → ℝ)
    (hnonneg : ∀ x ∈ l, 0 ≤ u x)
    (j : Fin l.length) : 0 ≤ u (l.get j) :=
  hnonneg _ (List.get_mem l j)

/-- An arbitrary set of list positions is dominated by the first
`k` positions when the list is descending and nonnegative. -/
theorem ordered_list_index_sum_le_prefix {α : Type*}
    (l : List α) (u : α → ℝ)
    (horder : l.Pairwise (fun x y => u x ≥ u y))
    (hnonneg : ∀ x ∈ l, 0 ≤ u x)
    (S : Finset (Fin l.length)) {k : ℕ}
    (hk : k ≤ l.length) (hcard : S.card ≤ k) :
    (∑ j ∈ S, u (l.get j)) ≤
      ∑ j : Fin k, u (l.get (Fin.castLE hk j)) :=
  antitone_sum_subset_le_prefix (fun j => u (l.get j))
    (pairwise_score_antitone l u horder)
    (list_score_nonneg l u hnonneg) S hk hcard

end FairDivision
