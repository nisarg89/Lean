import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedCount
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakInequalityBasisWitness

/-!
# Exact weak-system witness search using reduced Cramer bases

This scanner has the same exact mathematical behavior as the generic
full-row Cramer scanner, but each candidate solves only the original-variable
block on omitted slack rows. The candidate count and determinant order are
bounded independently of the number of weak inequalities when the original
coordinate count is fixed. A bit-operation runtime theorem is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exact test of one full selected weak-slack basis using the reduced
Cramer candidate. -/
def weakSlackReducedBasisAccepted {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) : Bool :=
  if hcard : S.card = r then
    let z := weakSlackReducedBasisCandidate A b S hcard
    decide (∀ j, 0 ≤ z j) &&
      decide ((standardRestrictedMatrix (weakSlackFinMatrix A) S).mulVec z = b)
  else false

/-- A passing basis returns its zero-extended weak-slack vector. -/
def weakSlackReducedBasisCandidate? {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) : Option (Fin (c + c + r) → ℚ) :=
  if hcard : S.card = r then
    if weakSlackReducedBasisAccepted A b S = true then
      some (standardExtendZero S
        (weakSlackReducedBasisCandidate A b S hcard))
    else none
  else none

/-- First exact reduced-basis witness among the deterministic full-basis
list. -/
def weakSlackReducedWitnessSearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) :
    Option (Fin (c + c + r) → ℚ) :=
  (standardBasisCandidateList r (c + c + r)).findSome? fun T =>
    weakSlackReducedBasisCandidate? A b (ofColex T)

/-- Decode the reduced weak-slack search into an unrestricted rational
solution of the original weak inequalities. -/
def weakReducedWitnessSearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) :
    Option (Fin c → ℚ) :=
  (weakSlackReducedWitnessSearch A b).map fun z =>
    weakSlackDecode (z ∘ (weakSlackFinEquiv r c).symm)

/-- Exact acceptance criterion of one selected reduced basis. -/
theorem weakSlackReducedBasisAccepted_iff {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) :
    weakSlackReducedBasisAccepted A b S = true ↔
      ∃ hcard : S.card = r,
        (∀ j, 0 ≤ weakSlackReducedBasisCandidate A b S hcard j) ∧
        (standardRestrictedMatrix (weakSlackFinMatrix A) S).mulVec
          (weakSlackReducedBasisCandidate A b S hcard) = b := by
  classical
  by_cases h : S.card = r
  · simp [weakSlackReducedBasisAccepted, h, Bool.and_eq_true]
  · simp [weakSlackReducedBasisAccepted, h]

/-- Every accepted reduced basis yields a standard-form feasible vector. -/
theorem weakSlackReducedBasisCandidate_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r)))
    (x : Fin (c + c + r) → ℚ)
    (h : weakSlackReducedBasisCandidate? A b S = some x) :
    StandardFeasible (weakSlackFinMatrix A) b x := by
  unfold weakSlackReducedBasisCandidate? at h
  split_ifs at h with hcard hacc
  · have hx : x = standardExtendZero S
        (weakSlackReducedBasisCandidate A b S hcard) := by
      simpa using h.symm
    subst x
    obtain ⟨_, hnonneg, heq⟩ :=
      (weakSlackReducedBasisAccepted_iff A b S).mp hacc
    constructor
    · intro j
      by_cases hj : j ∈ S
      · simpa [standardExtendZero, hj] using hnonneg ⟨j, hj⟩
      · simp [standardExtendZero, hj]
    · rw [standardRestricted_mulVec]
      exact heq

/-- Every full independent feasible weak-slack basis passes the reduced
candidate test. -/
theorem weakSlackReducedBasisAccepted_of_feasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r)
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (weakSlackFinMatrix A) S).col)
    (z : S → ℚ) (hznonneg : ∀ j, 0 ≤ z j)
    (hz : (standardRestrictedMatrix (weakSlackFinMatrix A) S).mulVec z = b) :
    weakSlackReducedBasisAccepted A b S = true := by
  have hcand := weakSlackReducedBasisCandidate_eq_of_solution
    A b S hcard hLI z hz
  exact (weakSlackReducedBasisAccepted_iff A b S).mpr
    ⟨hcard, by simpa [hcand] using hznonneg,
      by simpa [hcand] using hz⟩

/-- A passing selected basis appears in the computable list. -/
theorem weakSlackReducedBasisCandidateList_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r)))
    (hcard : S.card = r)
    (hacc : weakSlackReducedBasisAccepted A b S = true) :
    weakSlackReducedWitnessSearch A b ≠ none := by
  have hlist : toColex S ∈ standardBasisCandidateList r (c + c + r) := by
    simp [standardBasisCandidateList_eq_selected, Finset.mem_sort, hcard]
  have hcand : weakSlackReducedBasisCandidate? A b S ≠ none := by
    simp [weakSlackReducedBasisCandidate?, hcard, hacc]
  intro hnone
  have hall : ∀ T ∈ standardBasisCandidateList r (c + c + r),
      weakSlackReducedBasisCandidate? A b (ofColex T) = none :=
    (List.findSome?_eq_none_iff).mp hnone
  have hnoneS : weakSlackReducedBasisCandidate? A b S = none := by
    simpa using hall (toColex S) hlist
  exact hcand hnoneS

/-- The reduced witness search returns only feasible weak systems. -/
theorem weakSlackReducedWitnessSearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin (c + c + r) → ℚ)
    (h : weakSlackReducedWitnessSearch A b = some x) :
    StandardFeasible (weakSlackFinMatrix A) b x := by
  obtain ⟨T, _, hT⟩ := List.exists_of_findSome?_eq_some h
  exact weakSlackReducedBasisCandidate_sound A b (ofColex T) x hT

/-- Every feasible rational weak-slack system yields a reduced-basis
witness. -/
theorem weakSlackReducedWitnessSearch_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (y : Fin (c + c + r) → ℚ)
    (hy : StandardFeasible (weakSlackFinMatrix A) b y) :
    weakSlackReducedWitnessSearch A b ≠ none := by
  classical
  obtain ⟨S, z, hcard, hLI, hnonneg, heq⟩ :=
    exists_full_basis_feasible_of_span
      (weakSlackFinMatrix A) b (weakSlackFinMatrix_span A) y hy
  exact weakSlackReducedBasisCandidateList_complete A b S hcard
    (weakSlackReducedBasisAccepted_of_feasible A b S hcard hLI z hnonneg heq)

/-- Soundness of the decoded optimized weak-inequality solver. -/
theorem weakReducedWitnessSearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ) (h : weakReducedWitnessSearch A b = some x) :
    WeakFeasible A b x := by
  unfold weakReducedWitnessSearch at h
  cases hbase : weakSlackReducedWitnessSearch A b with
  | none => simp [hbase] at h
  | some z =>
      have hx : weakSlackDecode
          (z ∘ (weakSlackFinEquiv r c).symm) = x := by
        simpa [hbase] using h
      rw [← hx]
      have hz := weakSlackReducedWitnessSearch_sound A b z hbase
      exact weakSlackDecode_feasible A b
        (z ∘ (weakSlackFinEquiv r c).symm)
        ((weakSlackFin_feasible_iff A b z).mp hz)

/-- Completeness of the decoded optimized weak-inequality solver. -/
theorem weakReducedWitnessSearch_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ) (hx : WeakFeasible A b x) :
    weakReducedWitnessSearch A b ≠ none := by
  let z := (weakSlackEncode A b x) ∘ weakSlackFinEquiv r c
  have hz : StandardFeasible (weakSlackFinMatrix A) b z :=
    (weakSlackFin_feasible_iff A b z).mpr (by
      simpa [z, Function.comp_def] using weakSlackEncode_feasible A b x hx)
  have hbase := weakSlackReducedWitnessSearch_complete A b z hz
  unfold weakReducedWitnessSearch
  cases h : weakSlackReducedWitnessSearch A b with
  | none => exact (hbase h).elim
  | some y => simp [h]

end FairDivision.FE
