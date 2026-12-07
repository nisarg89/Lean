import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingScaling

/-!
# Selecting a fixed inverse-polynomial tolerance below the old error

The old matching hardness may expose its positive error as a real constant.
Mathlib rational density selects a smaller positive rational constant; the
linear polynomial below gives the current source's fixed inverse-polynomial
error. This removes scalar choice obligations without changing the matching
problem or imposing any algorithmic task on the user.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.NormalizedSourceFromExisting

open FEBlueprint.CurrentExactHardness

/-- A single linear rational polynomial works at every positive market size,
with a tolerance no greater than both one and the older positive error. -/
theorem exists_linear_source_tolerance (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℚ, 0 ≤ c ∧
      (∀ n, 0 < n → 0 < delta (Polynomial.X + Polynomial.C c) n) ∧
      (∀ n, 0 < n → delta (Polynomial.X + Polynomial.C c) n ≤ 1) ∧
      (∀ n, 0 < n → (delta (Polynomial.X + Polynomial.C c) n : ℝ) ≤ ε) := by
  obtain ⟨q, hq, hSmall⟩ := exists_pos_rat_lt (lt_min hε (by norm_num : (0 : ℝ) < 1))
  have hqε : (q : ℝ) ≤ ε := (lt_min_iff.mp hSmall).1.le
  have hqOne : q ≤ 1 := by
    exact_mod_cast (lt_min_iff.mp hSmall).2.le
  let f : Polynomial ℚ := Polynomial.X + Polynomial.C q⁻¹
  have hEval (n : ℕ) : delta f n = ((n : ℚ) + q⁻¹)⁻¹ := by
    simp only [f, delta, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hDen (n : ℕ) : 0 < (n : ℚ) + q⁻¹ :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (inv_pos.mpr hq)
  have hBound (n : ℕ) : delta f n ≤ q := by
    rw [hEval]
    calc
      ((n : ℚ) + q⁻¹)⁻¹ ≤ (q⁻¹)⁻¹ :=
        (inv_le_inv₀ (hDen n) (inv_pos.mpr hq)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
      _ = q := inv_inv q
  refine ⟨q⁻¹, (inv_pos.mpr hq).le, ?_, ?_, ?_⟩
  · intro n _
    rw [hEval]
    exact inv_pos.mpr (hDen n)
  · intro n _
    exact (hBound n).trans hqOne
  · intro n _
    have hRat : (delta f n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hBound n
    exact hRat.trans hqε


/-- The earlier polynomial interface is retained as a direct wrapper. -/
theorem exists_source_tolerance (ε : ℝ) (hε : 0 < ε) :
    ∃ f : Polynomial ℚ,
      (∀ n, 0 < n → 0 < delta f n) ∧
      (∀ n, 0 < n → delta f n ≤ 1) ∧
      (∀ n, 0 < n → (delta f n : ℝ) ≤ ε) := by
  obtain ⟨c, _, hPositive, hOne, hError⟩ := exists_linear_source_tolerance ε hε
  exact ⟨Polynomial.X + Polynomial.C c, hPositive, hOne, hError⟩

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.exists_linear_source_tolerance
#print axioms FEBlueprint.NormalizedSourceFromExisting.exists_source_tolerance
