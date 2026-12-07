import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Adaptive exact basis enumeration

The generic full-basis list requests `r` selected columns from a `c`-column
universe. For `r ≤ c` the same basis can be identified by its `c-r`
omitted columns. This implementation uses whichever requested subset size
is smaller, then sorts the resulting selected sets in the usual colex order.
The `r > c` case retains the old empty selected-size request.

`adaptiveBasisFinset_eq_selected` proves this changes no mathematical value,
including the degenerate cases. The cost benefit comes from the pinned
`List.sublistsLenAux` recursion underlying `Finset.powersetCard`: its call
tree is polynomial when the requested subset size is fixed.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Full bases, generated from the smaller side of the subset/complement pair. -/
def adaptiveBasisFinset (r c : ℕ) : Finset (Finset (Fin c)) :=
  if r ≤ c ∧ c - r < r then
    ((Finset.univ : Finset (Fin c)).powersetCard (c - r)).image
      (fun T => Tᶜ)
  else
    (Finset.univ : Finset (Fin c)).powersetCard r

/-- The adaptive generator contains exactly the traditional selected bases. -/
theorem adaptiveBasisFinset_eq_selected (r c : ℕ) :
    adaptiveBasisFinset r c =
      (Finset.univ : Finset (Fin c)).powersetCard r := by
  classical
  unfold adaptiveBasisFinset
  split_ifs with hsmall
  · ext S
    simp only [Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨T, hT, rfl⟩
      have hcard := Finset.card_add_card_compl T
      simp only [Fintype.card_fin] at hcard
      omega
    · intro hS
      refine ⟨Sᶜ, ?_, by simp⟩
      have hcard := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at hcard
      omega
  · rfl

/-- The scanner's deterministic colex list, with the cheaper generator. -/
def standardBasisCandidateListAdaptive (r c : ℕ) :
    List (Colex (Finset (Fin c))) :=
  (adaptiveBasisFinset r c).image
    (toColex : Finset (Fin c) → Colex (Finset (Fin c))) |>.sort (· ≤ ·)

/-- Exact list value of the adaptive implementation before switching the
shared scanner definition. -/
theorem standardBasisCandidateListAdaptive_eq_selected (r c : ℕ) :
    standardBasisCandidateListAdaptive r c =
      (((Finset.univ : Finset (Fin c)).powersetCard r).image
        (toColex : Finset (Fin c) → Colex (Finset (Fin c)))).sort
          (· ≤ ·) := by
  unfold standardBasisCandidateListAdaptive
  rw [adaptiveBasisFinset_eq_selected]

/-- In a boxed system with a nonempty weak-row family, the adaptive path
actually enumerates the `d` omitted columns. -/
theorem adaptiveBasisFinset_boxed (r d : ℕ) (hr : 0 < r) :
    adaptiveBasisFinset (r + d) (d + (r + d)) =
      ((Finset.univ : Finset (Fin (d + (r + d)))).powersetCard d).image
        (fun T => Tᶜ) := by
  have hsmall : r + d ≤ d + (r + d) ∧
      d + (r + d) - (r + d) < r + d := by omega
  have hd : d + (r + d) - (r + d) = d := by omega
  have hsmall' : r + d ≤ d + (r + d) ∧ d < r + d := by omega
  simp only [adaptiveBasisFinset, hd, if_pos hsmall']

end FairDivision.FE
