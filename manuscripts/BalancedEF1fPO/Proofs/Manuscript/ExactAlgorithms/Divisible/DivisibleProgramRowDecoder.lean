import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleProgramRows

/-!
# Decode rational supported-face LP rows

This shared decoder converts the seven families of rational weak inequalities
into the paper's allocation-level equal-mass, envy, and support properties.
Both the real-to-rational existence argument and the exact witness scanner
use this same statement.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational vector satisfying every supported-face LP row is an
allocation feasible for the manuscript's rational divisible face. -/
theorem rationalDivisibleFaceFeasible_of_program_rows
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (z : Fin n × Fin m → ℚ)
    (hz : ∀ row : DivisibleProgramRow n m,
      divisibleProgramB β ζ row ≤
        ∑ k : Fin n × Fin m,
          divisibleProgramA v β ζ row k * z k) :
    RationalDivisibleFaceFeasible v β ζ (fun i g => z (i, g)) := by
  classical
  let A := divisibleProgramA v β ζ
  let b : DivisibleProgramRow n m → ℚ := divisibleProgramB β ζ
  let y : Fin n → Fin m → ℚ := fun i g => z (i, g)
  unfold RationalDivisibleFaceFeasible
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i g
    have h := hz (.nonneg i g)
    simpa [A, b, divisibleProgramA, divisibleProgramB, y] using h
  · intro g
    have hlo := hz (.columnLower g)
    have hhi := hz (.columnUpper g)
    simp [A, b, divisibleProgramA, divisibleProgramB,
      Fintype.sum_prod_type, y] at hlo hhi
    linarith
  · intro i
    have hlo := hz (.rowLower i)
    have hhi := hz (.rowUpper i)
    simp [A, b, divisibleProgramA, divisibleProgramB,
      Fintype.sum_prod_type] at hlo hhi
    rw [Finset.sum_comm] at hlo hhi
    simp [y, Finset.sum_neg_distrib] at hlo hhi
    linarith
  · intro i j
    have h := hz (.envy i j)
    simp [A, b, divisibleProgramA, divisibleProgramB,
      Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib,
      mul_comm] at h
    have hv (a : Fin n) :
        (∑ g : Fin m, v i g * z (a, g)) =
          ∑ g : Fin m, y a g * v i g := by
      apply Finset.sum_congr rfl
      intro g _
      simp [y, mul_comm]
    rw [hv i, hv j] at h
    exact h
  · intro i g hig j
    by_cases hmax : IsRationalMaximizer v β ζ i g
    · exact hmax j
    · have hn : 0 ≤ y i g := by
        have h := hz (.nonneg i g)
        simpa [A, b, divisibleProgramA, divisibleProgramB, y] using h
      have hi := hz (.supported i g)
      have hnonpos : y i g ≤ 0 := by
        simpa [A, b, divisibleProgramA, divisibleProgramB,
          hmax, y, ite_mul] using hi
      exact False.elim (hig (le_antisymm hnonpos hn))

end FairDivision.FE
