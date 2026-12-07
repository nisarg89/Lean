import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceMatrix

/-!
# Real feasible points in the utility-space improvement LP

A finite convex combination of integral utility vectors gives the allocation
columns of the manuscript's utility-space LP; its gain coordinates are the
componentwise improvements over the chosen baseline.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The utility-space matrix's gain row, interpreted over the reals. -/
theorem utilitySpaceMatrix_real_gain_row {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (x : Fin (c + n) → ℝ) (i : Fin n) :
    ((((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).map
      (Rat.castHom ℝ)).mulVec x) (Fin.castAdd 1 i) =
      (∑ j : Fin c, ((u j i - base i : ℤ) : ℝ) *
        x (Fin.castAdd n j)) - x (Fin.natAdd c i) := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add,
    utilitySpaceMatrix, Finset.sum_ite_eq, sub_eq_add_neg]

/-- The utility-space matrix's normalization row over the reals. -/
theorem utilitySpaceMatrix_real_normalization_row {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (x : Fin (c + n) → ℝ) :
    ((((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).map
      (Rat.castHom ℝ)).mulVec x) (Fin.last n) =
      ∑ j : Fin c, x (Fin.castAdd n j) := by
  have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    apply Fin.ext
    simp
  rw [hlast]
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add,
    utilitySpaceMatrix, Fin.addCases_right]

/-- The utility-space cost counts the gain coordinates over the reals. -/
theorem utilitySpaceCost_real_eq_sum_gains {n c : ℕ}
    (x : Fin (c + n) → ℝ) :
    (∑ j : Fin (c + n), (utilitySpaceCost j : ℝ) * x j) =
      ∑ i : Fin n, x (Fin.natAdd c i) := by
  simp [Fin.sum_univ_add, utilitySpaceCost]

/-- Put convex coefficients and their componentwise gains into one real LP
point. -/
def utilitySpaceRealPoint {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (t : Fin c → ℝ) : Fin (c + n) → ℝ :=
  Fin.addCases t
    (fun i => ∑ j : Fin c,
      t j * ((u j i - base i : ℤ) : ℝ))

/-- A strict Pareto improvement in a finite convex combination yields a
positive real feasible point of the manuscript's utility-space LP. -/
theorem utilitySpaceRealPoint_feasible_positive {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (t : Fin c → ℝ)
    (htnonneg : ∀ j, 0 ≤ t j)
    (htsum : ∑ j : Fin c, t j = 1)
    (hgain : ∀ i : Fin n,
      0 ≤ ∑ j : Fin c, t j * ((u j i - base i : ℤ) : ℝ))
    (hstrict : ∃ i : Fin n,
      0 < ∑ j : Fin c, t j * ((u j i - base i : ℤ) : ℝ)) :
    (∀ j, 0 ≤ utilitySpaceRealPoint u base t j) ∧
    ((((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).map
      (Rat.castHom ℝ)).mulVec (utilitySpaceRealPoint u base t) =
      fun i => ((utilitySpaceRhs i : ℚ) : ℝ)) ∧
    0 < ∑ j : Fin (c + n),
      (utilitySpaceCost j : ℝ) * utilitySpaceRealPoint u base t j := by
  constructor
  · intro j
    induction j using Fin.addCases with
    | left j => simpa [utilitySpaceRealPoint] using htnonneg j
    | right i => simpa [utilitySpaceRealPoint] using hgain i
  constructor
  · funext row
    induction row using Fin.addCases with
    | left i =>
      rw [utilitySpaceMatrix_real_gain_row]
      simp [utilitySpaceRealPoint, utilitySpaceRhs, mul_comm]
    | right k =>
      have hlast : Fin.natAdd n k = Fin.last n := by
        have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
        subst k
        apply Fin.ext
        simp
      rw [hlast]
      rw [utilitySpaceMatrix_real_normalization_row]
      have hrhs : ((utilitySpaceRhs (Fin.last n) : ℚ) : ℝ) = 1 := by
        rw [← hlast]
        simp [utilitySpaceRhs, Fin.addCases_right]
      rw [hrhs]
      simpa [utilitySpaceRealPoint] using htsum
  · rw [utilitySpaceCost_real_eq_sum_gains]
    simpa [utilitySpaceRealPoint] using
      (Finset.sum_pos' (fun i _ => hgain i)
        (by obtain ⟨i, hi⟩ := hstrict
            exact ⟨i, Finset.mem_univ i, hi⟩))

end FairDivision.FE
