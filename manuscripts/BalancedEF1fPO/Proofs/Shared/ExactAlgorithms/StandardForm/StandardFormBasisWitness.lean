import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisSearchCorrect
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisAdaptiveCore
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Sort

/-!
# A computable rational witness from the exact full-basis scan

Colex order gives a deterministic, computable list of row-size subsets of
numbered columns. The first passing Cramer candidate is returned as an
`Option` vector. This closes witness extraction for exact rational LP
feasibility; the generic determinant implementation is still not a
polynomial bit-time LP algorithm.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A passing selected basis yields its extended nonnegative Cramer vector. -/
def standardBasisCandidate? {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin c)) : Option (Fin c → ℚ) :=
  if hcard : S.card = r then
    if standardBasisAccepted A b S = true then
      some (standardExtendZero S
        (standardBasisCramerCandidate A b S hcard))
    else none
  else none

/-- Deterministic colex enumeration of full column subsets. The
adaptive implementation enumerates the smaller of the selected and omitted
sides before sorting to the original list. -/
def standardBasisCandidateList (r c : ℕ) :
    List (Colex (Finset (Fin c))) :=
  standardBasisCandidateListAdaptive r c

/-- The adaptive implementation is exactly the historical selected-subset
colex list, including its order and the `r > c` case. -/
theorem standardBasisCandidateList_eq_selected (r c : ℕ) :
    standardBasisCandidateList r c =
      (((Finset.univ : Finset (Fin c)).powersetCard r).image
        (toColex : Finset (Fin c) → Colex (Finset (Fin c)))).sort
          (· ≤ ·) :=
  standardBasisCandidateListAdaptive_eq_selected r c

/-- Return the first passing rational full-basis point, if one exists. -/
def standardBasisWitnessSearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) :
    Option (Fin c → ℚ) :=
  (standardBasisCandidateList r c).findSome? fun T =>
    standardBasisCandidate? A b (ofColex T)

/-- The local witness operation returns only feasible vectors. -/
theorem standardBasisCandidate_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin c)) (x : Fin c → ℚ)
    (h : standardBasisCandidate? A b S = some x) :
    StandardFeasible A b x := by
  unfold standardBasisCandidate? at h
  split_ifs at h with hcard hacc
  · have hx : x = standardExtendZero S
        (standardBasisCramerCandidate A b S hcard) := by
      simpa using h.symm
    subst x
    obtain ⟨_, hnonneg, heq⟩ :=
      (standardBasisAccepted_iff A b S).mp hacc
    constructor
    · intro j
      by_cases hj : j ∈ S
      · simpa [standardExtendZero, hj] using hnonneg ⟨j, hj⟩
      · simp [standardExtendZero, hj]
    · rw [standardRestricted_mulVec]
      exact heq

/-- Every accepted full basis appears in the computable list and gives a
nonempty candidate. -/
theorem standardBasisCandidateList_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin c))
    (hS : S ∈ (Finset.univ : Finset (Fin c)).powersetCard r)
    (hacc : standardBasisAccepted A b S = true) :
    standardBasisWitnessSearch A b ≠ none := by
  have hcard : S.card = r := (Finset.mem_powersetCard.mp hS).2
  have hlist : toColex S ∈ standardBasisCandidateList r c := by
    simp [standardBasisCandidateList_eq_selected, Finset.mem_sort, hcard]
  have hcand : standardBasisCandidate? A b S ≠ none := by
    simp [standardBasisCandidate?, hcard, hacc]
  intro hnone
  have hall : ∀ T ∈ standardBasisCandidateList r c,
      standardBasisCandidate? A b (ofColex T) = none :=
    (List.findSome?_eq_none_iff).mp hnone
  have hnoneS : standardBasisCandidate? A b S = none := by
    simpa using hall (toColex S) hlist
  exact hcand hnoneS

/-- A returned basis-search witness satisfies the standard-form rows. -/
theorem standardBasisWitnessSearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ)
    (h : standardBasisWitnessSearch A b = some x) :
    StandardFeasible A b x := by
  obtain ⟨T, _, hT⟩ :=
    List.exists_of_findSome?_eq_some h
  exact standardBasisCandidate_sound A b (ofColex T) x hT

/-- Under the spanning-column hypothesis, every feasible standard-form
system returns some rational vector. -/
theorem standardBasisWitnessSearch_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y) :
    standardBasisWitnessSearch A b ≠ none := by
  have hsearch := standardBasisFeasibilitySearch_complete A b hspan y hy
  unfold standardBasisFeasibilitySearch at hsearch
  obtain ⟨S, hS, hacc⟩ :=
    (standardBasisFold_eq_true_iff
      ((Finset.univ : Finset (Fin c)).powersetCard r)
      (standardBasisAccepted A b)).mp hsearch
  exact standardBasisCandidateList_complete A b S hS hacc

end FairDivision.FE
