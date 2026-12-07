import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBoundedFullBasis
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisWitness
import Mathlib.Data.List.MinMax

/-!
# Exact objective-maximizing full-basis scan

This executable scan gathers every accepted rational Cramer vector and returns
one with maximum objective. On a bounded nonempty standard-form LP with
spanning columns, its output is at least as good as any feasible input. The
scan enumerates all full bases and makes no polynomial-time claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The deterministic list of all accepted Cramer vectors. -/
def standardBasisFeasibleList {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) :
    List (Fin c → ℚ) :=
  (standardBasisCandidateList r c).filterMap fun T =>
    standardBasisCandidate? A b (ofColex T)

/-- Return an accepted basis vector of maximum selected objective. -/
def standardBasisObjectiveSearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ) : Option (Fin c → ℚ) :=
  (standardBasisFeasibleList A b).argmax (standardObjective cost)

/-- Every vector in the feasible-candidate list solves the standard-form
constraints. -/
theorem standardBasisFeasibleList_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ)
    (hx : x ∈ standardBasisFeasibleList A b) :
    StandardFeasible A b x := by
  obtain ⟨T, _, hT⟩ := (List.mem_filterMap.mp hx)
  exact standardBasisCandidate_sound A b (ofColex T) x hT

/-- A returned maximum-objective vector is feasible. -/
theorem standardBasisObjectiveSearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ) (x : Fin c → ℚ)
    (hx : standardBasisObjectiveSearch A b cost = some x) :
    StandardFeasible A b x := by
  have hmem : x ∈ standardBasisFeasibleList A b :=
    List.argmax_mem (by simpa [standardBasisObjectiveSearch] using hx)
  exact standardBasisFeasibleList_sound A b x hmem

/-- Every bounded feasible rational point is weakly dominated in the chosen
objective by an actually returned full-basis vector. -/
theorem standardBasisObjectiveSearch_ge_of_bounded {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y)
    (B : ℚ)
    (hbounded : ∀ z : Fin c → ℚ,
      StandardFeasible A b z → ∀ j, z j ≤ B) :
    ∃ x : Fin c → ℚ,
      standardBasisObjectiveSearch A b cost = some x ∧
      StandardFeasible A b x ∧
      standardObjective cost y ≤ standardObjective cost x := by
  classical
  obtain ⟨S, z, hcard, hLI, hnonneg, heq, hobj⟩ :=
    exists_full_basis_objective_ge_of_bounded
      A b cost hspan y hy B hbounded
  have hcand : standardBasisCramerCandidate A b S hcard = z :=
    standardBasisCramerCandidate_eq_of_feasible A b S hcard hLI z heq
  have hacc : standardBasisAccepted A b S = true :=
    (standardBasisAccepted_iff A b S).mpr
      ⟨hcard, by simpa [hcand] using hnonneg,
        by simpa [hcand] using heq⟩
  have hS : S ∈ (Finset.univ : Finset (Fin c)).powersetCard r :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩
  have hlist : toColex S ∈ standardBasisCandidateList r c := by
    simp [standardBasisCandidateList_eq_selected, Finset.mem_sort, hcard]
  have hcandidate : standardBasisCandidate? A b S =
      some (standardExtendZero S z) := by
    simp [standardBasisCandidate?, hcard, hacc, hcand]
  have hmember : standardExtendZero S z ∈
      standardBasisFeasibleList A b := by
    apply List.mem_filterMap.mpr
    exact ⟨toColex S, hlist, by simpa using hcandidate⟩
  have hnonempty : standardBasisFeasibleList A b ≠ [] :=
    List.ne_nil_of_mem hmember
  cases hsearch : standardBasisObjectiveSearch A b cost with
  | none =>
      have harg :
          (standardBasisFeasibleList A b).argmax (standardObjective cost) = none :=
        hsearch
      have hempty : standardBasisFeasibleList A b = [] :=
        (List.argmax_eq_none
          (f := standardObjective cost)
          (l := standardBasisFeasibleList A b)).mp harg
      exact (hnonempty hempty).elim
  | some x =>
      have hxmem : x ∈
          (standardBasisFeasibleList A b).argmax (standardObjective cost) := by
        simpa [standardBasisObjectiveSearch] using hsearch
      have hmax : standardObjective cost (standardExtendZero S z) ≤
          standardObjective cost x :=
        List.le_of_mem_argmax hmember hxmem
      exact ⟨x, rfl, standardBasisObjectiveSearch_sound A b cost x hsearch,
        le_trans hobj hmax⟩

end FairDivision.FE
