import ArithmeticPrograms.LinearProgramming.FiniteLP
import FairDivision.Computation.Optimization.Duality.BalancedDual

/-!
# The balanced assignment LP in standard finite form

Four families of inequalities encode column equality and the lower/upper
row-size bounds. Variables are indexed by agent-item pairs.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The four inequality families of the balanced assignment LP. -/
abbrev BalancedRow (n m : ℕ) :=
  (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)

/-- Standard-form coefficient matrix for complete balanced assignment. -/
def balancedStandardA (n m : ℕ) :
    BalancedRow n m → (Fin n × Fin m) → ℝ
  | .inl (.inl g), j => if j.2 = g then 1 else 0
  | .inl (.inr g), j => if j.2 = g then -1 else 0
  | .inr (.inl i), j => if j.1 = i then 1 else 0
  | .inr (.inr i), j => if j.1 = i then -1 else 0

/-- Right-hand sides for the four balanced assignment constraints. -/
def balancedStandardB (n m : ℕ) : BalancedRow n m → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr (.inl _) => ((m / n : ℕ) : ℝ)
  | .inr (.inr _) => -(((m / n : ℕ) : ℝ) + 1)

/-- Cost vector turning weighted-welfare maximization into minimization. -/
def balancedStandardC {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α : Fin n → ℝ) (j : Fin n × Fin m) : ℝ :=
  -(α j.1 * v j.1 j.2)

/-- A column-lower inequality evaluates to its column sum. -/
theorem balancedStandardA_colLower {n m : ℕ}
    (x : Fin n × Fin m → ℝ) (g : Fin m) :
    (∑ j : Fin n × Fin m,
      balancedStandardA n m (.inl (.inl g)) j * x j) =
      ∑ i : Fin n, x (i, g) := by
  simp [balancedStandardA, Fintype.sum_prod_type]

/-- A column-upper inequality evaluates to the negative column sum. -/
theorem balancedStandardA_colUpper {n m : ℕ}
    (x : Fin n × Fin m → ℝ) (g : Fin m) :
    (∑ j : Fin n × Fin m,
      balancedStandardA n m (.inl (.inr g)) j * x j) =
      -(∑ i : Fin n, x (i, g)) := by
  simp [balancedStandardA, Fintype.sum_prod_type, Finset.sum_neg_distrib]

/-- A row-lower inequality evaluates to its row sum. -/
theorem balancedStandardA_rowLower {n m : ℕ}
    (x : Fin n × Fin m → ℝ) (i : Fin n) :
    (∑ j : Fin n × Fin m,
      balancedStandardA n m (.inr (.inl i)) j * x j) =
      ∑ g : Fin m, x (i, g) := by
  simp [balancedStandardA, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

/-- A row-upper inequality evaluates to the negative row sum. -/
theorem balancedStandardA_rowUpper {n m : ℕ}
    (x : Fin n × Fin m → ℝ) (i : Fin n) :
    (∑ j : Fin n × Fin m,
      balancedStandardA n m (.inr (.inr i)) j * x j) =
      -(∑ g : Fin m, x (i, g)) := by
  simp [balancedStandardA, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Finset.sum_neg_distrib]

/-- The standard-form inequalities are exactly the manuscript's balanced
fractional allocation constraints. -/
theorem balancedStandardFeasible_iff {n m : ℕ}
    (x : Fin n × Fin m → ℝ) :
    ((∀ row : BalancedRow n m,
        balancedStandardB n m row ≤
          ∑ j : Fin n × Fin m, balancedStandardA n m row j * x j) ∧
      ∀ j : Fin n × Fin m, 0 ≤ x j) ↔
      IsBalancedFractional (fun i g => x (i, g)) := by
  constructor
  · rintro ⟨hrows, hnonneg⟩
    refine ⟨(fun i g => hnonneg (i, g)), ?_, ?_⟩
    · intro g
      have hlo := hrows (.inl (.inl g))
      have hhi := hrows (.inl (.inr g))
      rw [balancedStandardA_colLower] at hlo
      rw [balancedStandardA_colUpper] at hhi
      simp only [balancedStandardB] at hlo hhi
      linarith
    · intro i
      have hlo := hrows (.inr (.inl i))
      have hhi := hrows (.inr (.inr i))
      rw [balancedStandardA_rowLower] at hlo
      rw [balancedStandardA_rowUpper] at hhi
      simp only [balancedStandardB] at hlo hhi
      constructor <;> linarith
  · intro hx
    rcases hx with ⟨hnonneg, hcol, hrow⟩
    constructor
    · intro row
      cases row with
      | inl c =>
        cases c with
        | inl g =>
          simp [balancedStandardB, balancedStandardA_colLower, hcol g]
        | inr g =>
          simp [balancedStandardB, balancedStandardA_colUpper, hcol g]
      | inr c =>
        cases c with
        | inl i =>
          simpa [balancedStandardB, balancedStandardA_rowLower] using
            (hrow i).1
        | inr i =>
          simpa [balancedStandardB, balancedStandardA_rowUpper] using
            (neg_le_neg (hrow i).2)
    · intro j
      exact hnonneg j.1 j.2

/-- The standard-form minimization objective is negative weighted welfare. -/
theorem balancedStandard_cost_eq_neg_welfare {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (x : Fin n × Fin m → ℝ) :
    (∑ j : Fin n × Fin m, balancedStandardC v α j * x j) =
      -weightedWelfare v α (fun i g => x (i, g)) := by
  rw [Fintype.sum_prod_type]
  simp only [balancedStandardC, neg_mul, Finset.sum_neg_distrib]
  congr 1
  unfold weightedWelfare fractionalValue
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

end FairDivision.Optimization
