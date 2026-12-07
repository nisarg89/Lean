import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormObjectiveSearch

/-!
# Exact strict-objective test for bounded rational standard-form systems

The maximum-objective full-basis scan is used to decide whether a bounded
rational standard-form feasible region has a point with strictly positive
objective. This exact search is exponential in the number of columns.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Return a rational feasible basis vector only when its selected objective
is strictly positive. -/
def standardBasisPositiveObjectiveSearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ) : Option (Fin c → ℚ) :=
  match standardBasisObjectiveSearch A b cost with
  | none => none
  | some x => if 0 < standardObjective cost x then some x else none

/-- Every returned vector is feasible and has positive objective. -/
theorem standardBasisPositiveObjectiveSearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ) (x : Fin c → ℚ)
    (hx : standardBasisPositiveObjectiveSearch A b cost = some x) :
    StandardFeasible A b x ∧ 0 < standardObjective cost x := by
  unfold standardBasisPositiveObjectiveSearch at hx
  cases hsearch : standardBasisObjectiveSearch A b cost with
  | none => simp [hsearch] at hx
  | some y =>
      by_cases hy : 0 < standardObjective cost y
      · have hxy : y = x := by simpa [hsearch, hy] using hx
        subst x
        exact ⟨standardBasisObjectiveSearch_sound A b cost y hsearch, hy⟩
      · simp [hsearch, hy] at hx

/-- A bounded feasible system with a positive-objective point makes the
strict-objective scanner return a positive witness. -/
theorem standardBasisPositiveObjectiveSearch_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y)
    (hpositive : 0 < standardObjective cost y)
    (B : ℚ)
    (hbounded : ∀ z : Fin c → ℚ,
      StandardFeasible A b z → ∀ j, z j ≤ B) :
    ∃ x : Fin c → ℚ,
      standardBasisPositiveObjectiveSearch A b cost = some x ∧
      StandardFeasible A b x ∧
      0 < standardObjective cost x := by
  obtain ⟨x, hsearch, hfeas, hge⟩ :=
    standardBasisObjectiveSearch_ge_of_bounded
      A b cost hspan y hy B hbounded
  have hxpos : 0 < standardObjective cost x := lt_of_lt_of_le hpositive hge
  refine ⟨x, ?_, hfeas, hxpos⟩
  simp [standardBasisPositiveObjectiveSearch, hsearch, hxpos]

end FairDivision.FE
