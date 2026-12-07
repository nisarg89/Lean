import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceConvexRecovery
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceSemantics

/-!
# Recovering a balanced fractional allocation from a utility-space LP point

The utility-space matrix's allocation columns are balanced integral
allocations. Its normalization row gives convex coefficients, and its first
block makes each gain coordinate equal to the corresponding utility increase.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational feasible point of the finite utility-space LP yields a
balanced fractional allocation with exactly its gain coordinates. -/
theorem utilitySpace_feasible_recovers_fractional {n m c : ℕ}
    (v : Fin n → Fin m → ℤ)
    (A : Allocation n m)
    (family : Fin c → {B : Allocation n m // IsBalanced B})
    (y : Fin (c + n) → ℚ)
    (hy : StandardFeasible
      ((utilitySpaceMatrix
        (fun j i => integerUtility v (family j).1 i)
        (integerUtility v A)).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) y) :
    ∃ x : Fin n → Fin m → ℝ,
      IsBalancedFractional x ∧
      ∀ i : Fin n,
        fractionalValue (fun a g => (v a g : ℝ)) x i -
          (integerUtility v A i : ℝ) =
          (y (Fin.natAdd c i) : ℝ) := by
  let t : Fin c → ℝ := fun j => (y (Fin.castAdd n j) : ℝ)
  have htnonneg (j : Fin c) : 0 ≤ t j := by
    dsimp [t]
    exact_mod_cast hy.1 (Fin.castAdd n j)
  have hnorm := congrFun hy.2 (Fin.last n)
  rw [utilitySpaceMatrix_normalization_row] at hnorm
  have hrhs : (utilitySpaceRhs (Fin.last n) : ℚ) = 1 := by
    have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
      apply Fin.ext
      rfl
    rw [hlast]
    simp [utilitySpaceRhs]
  rw [hrhs] at hnorm
  have htsum : (∑ j : Fin c, t j) = 1 := by
    dsimp [t]
    exact_mod_cast hnorm
  let x := allocationMixture family t
  refine ⟨x, allocationMixture_balanced family t htnonneg htsum, ?_⟩
  intro i
  let u : Fin c → Fin n → ℤ :=
    fun j a => integerUtility v (family j).1 a
  let base : Fin n → ℤ := integerUtility v A
  have hrow := congrFun hy.2 (Fin.castAdd 1 i)
  rw [utilitySpaceMatrix_gain_row] at hrow
  have hrhsrow : (utilitySpaceRhs (Fin.castAdd 1 i) : ℚ) = 0 := by
    simp [utilitySpaceRhs]
  rw [hrhsrow] at hrow
  have hgainQ :
      (∑ j : Fin c,
        ((u j i - base i : ℤ) : ℚ) * y (Fin.castAdd n j)) =
        y (Fin.natAdd c i) := by
    dsimp [u, base] at hrow ⊢
    linarith
  have hgainR :
      (∑ j : Fin c,
        ((u j i - base i : ℤ) : ℝ) * t j) =
        (y (Fin.natAdd c i) : ℝ) := by
    dsimp [t]
    exact_mod_cast hgainQ
  have hvalue :
      fractionalValue (fun a g => (v a g : ℝ)) x i =
        ∑ j : Fin c, t j * (u j i : ℝ) := by
    simpa [x, u, integerUtility_cast_real] using
      (fractionalValue_allocationMixture
        (fun a g => (v a g : ℝ)) family t i)
  rw [hvalue]
  change (∑ j : Fin c, t j * (u j i : ℝ)) -
    (base i : ℝ) = (y (Fin.natAdd c i) : ℝ)
  calc
    (∑ j : Fin c, t j * (u j i : ℝ)) - (base i : ℝ) =
        (∑ j : Fin c, t j * (u j i : ℝ)) -
          (∑ j : Fin c, t j) * (base i : ℝ) := by
      simp [htsum]
    _ = ∑ j : Fin c,
          ((u j i - base i : ℤ) : ℝ) * t j := by
      simp_rw [Int.cast_sub, sub_mul]
      rw [Finset.sum_sub_distrib]
      rw [Finset.sum_mul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
    _ = (y (Fin.natAdd c i) : ℝ) := hgainR

end FairDivision.FE
