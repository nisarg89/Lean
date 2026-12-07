import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Prefix invariant for the physical copied-market category array

A counted writer stores the first `i` exact row-major categories in a
preallocated natural array, leaving later slots zero. One store
extends this invariant by one cell. This finite-list lemma isolates the
array mutation from the value-category proof.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Exact first-`i` entries of a target category array, with zero in
all unvisited slots. -/
def categoryPrefixArray (target : List ℕ) (i : ℕ) :
    List ℕ :=
  List.ofFn fun j : Fin target.length =>
    if j.val < i then target[j.val] else 0

theorem categoryPrefixArray_length
    (target : List ℕ) (i : ℕ) :
    (categoryPrefixArray target i).length = target.length := by
  simp [categoryPrefixArray]

theorem categoryPrefixArray_zero
    (target : List ℕ) :
    categoryPrefixArray target 0 =
      List.replicate target.length 0 := by
  simp [categoryPrefixArray]

theorem categoryPrefixArray_full
    (target : List ℕ) :
    categoryPrefixArray target target.length = target := by
  apply List.ext_getElem
  · simp [categoryPrefixArray]
  · intro j hj hk
    simp [categoryPrefixArray, hj]

theorem categoryPrefixArray_step
    (target : List ℕ) (i : ℕ)
    (hi : i < target.length) :
    (categoryPrefixArray target i).set i target[i] =
      categoryPrefixArray target (i + 1) := by
  apply List.ext_getElem
  · simp [categoryPrefixArray_length]
  · intro j hj hk
    by_cases hji : j = i
    · subst j
      simp [categoryPrefixArray, List.getElem_set,
        hi]
    · have hcmp : j < i ↔ j < i + 1 := by omega
      simp [categoryPrefixArray, List.getElem_set,
        hji, Ne.symm hji, hcmp, hj]

/-- The target's category value is available at every valid cursor. -/
theorem categoryPrefixArray_target_bounded
    (target : List ℕ)
    (hbound : ∀ t ∈ target, t ≤ 2)
    (i : ℕ) (hi : i < target.length) :
    target[i] ≤ 2 :=
  hbound target[i] (List.getElem_mem hi)

end FairDivision.FE.Hardness
