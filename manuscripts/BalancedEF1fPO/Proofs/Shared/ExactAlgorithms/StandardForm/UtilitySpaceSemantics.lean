import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilityVectorBounds

/-!
# Meaning of the utility-space Pareto LP rows

These identities expose the matrix form as the manuscript's equations:
`Σ_B t_B (u_i^B-u_i^A)-s_i=0`, `Σ_B t_B=1`, and objective `Σ_i s_i`.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The first matrix block states one agent's utility gain equation. -/
theorem utilitySpaceMatrix_gain_row {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (x : Fin (c + n) → ℚ) (i : Fin n) :
    ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).mulVec x
        (Fin.castAdd 1 i) =
      (∑ j : Fin c, ((u j i - base i : ℤ) : ℚ) *
        x (Fin.castAdd n j)) - x (Fin.natAdd c i) := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add,
    utilitySpaceMatrix, Finset.sum_ite_eq, sub_eq_add_neg]

/-- The final matrix row normalizes the allocation coefficients. -/
theorem utilitySpaceMatrix_normalization_row {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (x : Fin (c + n) → ℚ) :
    ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).mulVec x
        (Fin.last n) =
      ∑ j : Fin c, x (Fin.castAdd n j) := by
  have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    apply Fin.ext
    simp
  rw [hlast]
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add,
    utilitySpaceMatrix, Fin.addCases_right]

/-- The standard-form objective is precisely the sum of agent gains. -/
theorem utilitySpaceCost_eq_sum_gains {n c : ℕ}
    (x : Fin (c + n) → ℚ) :
    standardObjective utilitySpaceCost x =
      ∑ i : Fin n, x (Fin.natAdd c i) := by
  simp [standardObjective, Fin.sum_univ_add, utilitySpaceCost]

end FairDivision.FE
