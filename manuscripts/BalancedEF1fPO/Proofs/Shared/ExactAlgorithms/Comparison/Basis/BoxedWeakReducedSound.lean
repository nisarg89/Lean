import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedWeakReducedCandidate

/-!
# Soundness of the small-order boxed margin scan

The reduced candidate is accepted only after checking the unchanged boxed
standard-form equations. The row-sign and Cramer identity are needed for
completeness, not for these soundness statements.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exact acceptance criterion for a selected boxed basis. -/
theorem boxedReducedBasisAccepted_iff {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c)))) :
    boxedReducedBasisAccepted A b lo hi S = true ↔
      ∃ hcard : S.card = r + c,
        (∀ j, 0 ≤ boxedReducedBasisCandidate A b lo hi S hcard j) ∧
        (standardRestrictedMatrix (boxedWeakFinMatrix A) S).mulVec
          (boxedReducedBasisCandidate A b lo hi S hcard) =
            boxedWeakFinRhs A b lo hi := by
  classical
  by_cases h : S.card = r + c
  · simp [boxedReducedBasisAccepted, h, Bool.and_eq_true]
  · simp [boxedReducedBasisAccepted, h]

/-- A passing reduced candidate is a feasible boxed standard-form point. -/
theorem boxedReducedBasisCandidate_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c))))
    (x : Fin (c + (r + c)) → ℚ)
    (h : boxedReducedBasisCandidate? A b lo hi S = some x) :
    StandardFeasible (boxedWeakFinMatrix A)
      (boxedWeakFinRhs A b lo hi) x := by
  unfold boxedReducedBasisCandidate? at h
  split_ifs at h with hcard hacc
  · have hx : x = standardExtendZero S
        (boxedReducedBasisCandidate A b lo hi S hcard) := by
      simpa using h.symm
    subst x
    obtain ⟨_, hnonneg, heq⟩ :=
      (boxedReducedBasisAccepted_iff A b lo hi S).mp hacc
    constructor
    · intro j
      by_cases hj : j ∈ S
      · simpa [standardExtendZero, hj] using hnonneg ⟨j, hj⟩
      · simp [standardExtendZero, hj]
    · rw [standardRestricted_mulVec]
      exact heq

/-- Every member of the reduced candidate list is feasible. -/
theorem boxedReducedFeasibleList_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (x : Fin (c + (r + c)) → ℚ)
    (hx : x ∈ boxedReducedFeasibleList A b lo hi) :
    StandardFeasible (boxedWeakFinMatrix A)
      (boxedWeakFinRhs A b lo hi) x := by
  obtain ⟨T, _, hT⟩ := List.mem_filterMap.mp hx
  exact boxedReducedBasisCandidate_sound A b lo hi (ofColex T) x hT

end FairDivision.FE
