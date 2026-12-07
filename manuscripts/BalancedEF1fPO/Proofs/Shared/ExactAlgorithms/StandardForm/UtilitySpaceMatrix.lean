import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilityGainBasicGap

/-!
# The manuscript's finite utility-space improvement matrix

The first block of columns represents integral allocations with utility
vectors `u`; the second block represents nonnegative agent gains. The first
`n` rows state utility improvement, and the last row normalizes the convex
combination of allocations. The objective is the sum of gain coordinates.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Integer equality matrix for the utility-space Pareto-improvement LP. -/
def utilitySpaceMatrix {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) :
    Matrix (Fin (n + 1)) (Fin (c + n)) ℤ :=
  fun row col =>
    Fin.addCases
      (fun i : Fin n =>
        Fin.addCases
          (fun j : Fin c => u j i - base i)
          (fun j : Fin n => if i = j then -1 else 0) col)
      (fun _ : Fin 1 =>
        Fin.addCases (fun _ : Fin c => 1)
          (fun _ : Fin n => 0) col) row

/-- The utility-space LP has one unit right-hand-side entry. -/
def utilitySpaceRhs {n : ℕ} : Fin (n + 1) → ℤ :=
  Fin.addCases (fun _ : Fin n => 0) (fun _ : Fin 1 => 1)

/-- The utility-space objective counts only the gain variables. -/
def utilitySpaceCost {n c : ℕ} : Fin (c + n) → ℚ :=
  Fin.addCases (fun _ : Fin c => 0) (fun _ : Fin n => 1)

/-- Every utility-space objective coefficient is zero or one. -/
theorem utilitySpaceCost_zero_or_one {n c : ℕ}
    (j : Fin (c + n)) :
    utilitySpaceCost j = 0 ∨ utilitySpaceCost j = 1 := by
  induction j using Fin.addCases with
  | left j => simp [utilitySpaceCost]
  | right j => simp [utilitySpaceCost]

/-- If each candidate and base utility has absolute value at most `U`,
all integer matrix coefficients are bounded by `2U+1`. -/
theorem utilitySpaceMatrix_entry_abs_le {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i, |u j i| ≤ (U : ℤ))
    (hbase : ∀ i, |base i| ≤ (U : ℤ))
    (row : Fin (n + 1)) (col : Fin (c + n)) :
    |utilitySpaceMatrix u base row col| ≤
      ((2 * U + 1 : ℕ) : ℤ) := by
  induction row using Fin.addCases with
  | left i =>
    induction col using Fin.addCases with
    | left j =>
      have huj := abs_le.mp (hu j i)
      have hb := abs_le.mp (hbase i)
      simp only [utilitySpaceMatrix, Fin.addCases_left]
      apply abs_le.mpr
      constructor <;> push_cast <;> linarith
    | right j =>
      by_cases hij : i = j
      · simp [utilitySpaceMatrix, hij]
      · simp [utilitySpaceMatrix, hij]
        omega
  | right last =>
    induction col using Fin.addCases with
    | left j => simp [utilitySpaceMatrix]
    | right j =>
      simp [utilitySpaceMatrix]
      omega

/-- The arithmetic gap theorem specialized to the manuscript's utility LP
matrix, conditional on attainment of a positive optimum. -/
theorem positive_utilitySpace_optimum_gain_ge {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i, |u j i| ≤ (U : ℤ))
    (hbase : ∀ i, |base i| ≤ (U : ℤ))
    (hex : ∃ y : Fin (c + n) → ℚ,
      IsOptimalStandardSolution
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
        (fun i => (utilitySpaceRhs i : ℚ)) utilitySpaceCost y ∧
      0 < standardObjective utilitySpaceCost y) :
    ∃ x : Fin (c + n) → ℚ,
      IsOptimalStandardSolution
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
        (fun i => (utilitySpaceRhs i : ℚ)) utilitySpaceCost x ∧
      IsBasicStandardSolution
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)) x ∧
      1 / ((((n + 1).factorial : ℕ) : ℚ) *
        ((n + 1) * (2 * U + 1) ^ 2 + 1 : ℕ) ^ (n + 1)) ≤
        standardObjective utilitySpaceCost x := by
  exact positive_optimal_standard_gain_ge
    (utilitySpaceMatrix u base) utilitySpaceRhs utilitySpaceCost
    (2 * U + 1)
    (utilitySpaceMatrix_entry_abs_le u base U hu hbase)
    utilitySpaceCost_zero_or_one hex

end FairDivision.FE
