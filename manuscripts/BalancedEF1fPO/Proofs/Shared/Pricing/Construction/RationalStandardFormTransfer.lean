import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalFeasibilityTransfer
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormLP

/-!
# Rational positive points in integer standard-form LPs

A rational equality-and-nonnegativity system can be expressed as rational
weak inequalities. Fourier-Motzkin transfer therefore turns a real feasible
point with strictly positive rational objective into a rational feasible
point with strictly positive objective.
-/

set_option autoImplicit false

namespace FairDivision.FE

private def standardIneqMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    ((Fin r ⊕ Fin r) ⊕ Fin c) → Fin c → ℚ
  | Sum.inl (Sum.inl i), j => A i j
  | Sum.inl (Sum.inr i), j => -A i j
  | Sum.inr k, j => if j = k then 1 else 0

private def standardIneqRhs {r c : ℕ}
    (b : Fin r → ℚ) : ((Fin r ⊕ Fin r) ⊕ Fin c) → ℚ
  | Sum.inl (Sum.inl i) => b i
  | Sum.inl (Sum.inr i) => -b i
  | Sum.inr _ => 0

/-- A real positive feasible point for a rational standard-form LP has a
rational positive feasible counterpart. -/
theorem rational_positive_standard_of_real {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ) (x : Fin c → ℝ)
    (hxnonneg : ∀ j, 0 ≤ x j)
    (hxeq : (A.map (Rat.castHom ℝ)).mulVec x =
      fun i => (b i : ℝ))
    (hxpos : 0 < ∑ j : Fin c, (cost j : ℝ) * x j) :
    ∃ y : Fin c → ℚ,
      StandardFeasible A b y ∧
      0 < standardObjective cost y := by
  let M := standardIneqMatrix A
  let rhs : ((Fin r ⊕ Fin r) ⊕ Fin c) → ℚ := standardIneqRhs b
  have hreal (row : ((Fin r ⊕ Fin r) ⊕ Fin c)) :
      (rhs row : ℝ) ≤ ∑ j : Fin c, (M row j : ℝ) * x j := by
    rcases row with ((i | i) | k)
    · have hi := congrFun hxeq i
      simpa [M, rhs, standardIneqMatrix, standardIneqRhs,
        Matrix.mulVec_apply_eq_sum] using hi.ge
    · have hi := congrFun hxeq i
      have hsum : (∑ j : Fin c, (-A i j : ℚ) * x j) =
          -(∑ j : Fin c, (A i j : ℚ) * x j) := by
        simp [Finset.sum_neg_distrib]
      dsimp [M, rhs, standardIneqMatrix, standardIneqRhs]
      rw [hsum]
      have hi' : (∑ j : Fin c, (A i j : ℝ) * x j) = b i := by
        simpa [Matrix.mulVec_apply_eq_sum] using hi
      push_cast
      rw [hi']
    · dsimp [M, rhs, standardIneqMatrix, standardIneqRhs]
      rw [Finset.sum_eq_single k]
      · simpa using hxnonneg k
      · intro j _ hj
        simp [hj]
      · simp
  obtain ⟨y, hy, hypos⟩ :=
    rational_positive_objective_of_real M rhs cost x hreal hxpos
  refine ⟨y, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro k
      have hk := hy (Sum.inr k)
      simpa [M, rhs, standardIneqMatrix, standardIneqRhs,
        Finset.sum_ite_eq'] using hk
    · funext i
      have hle := hy (Sum.inl (Sum.inl i))
      have hge := hy (Sum.inl (Sum.inr i))
      have hsum : (∑ j : Fin c, (-A i j) * y j) =
          -(∑ j : Fin c, A i j * y j) := by
        simp [Finset.sum_neg_distrib]
      dsimp [M, rhs, standardIneqMatrix, standardIneqRhs] at hle hge
      rw [hsum] at hge
      have heq : (∑ j : Fin c, A i j * y j) = b i := by linarith
      simpa [Matrix.mulVec_apply_eq_sum] using heq
  · simpa [standardObjective] using hypos

end FairDivision.FE
