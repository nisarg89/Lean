import FairDivision.Markets.Matching.HardnessMatchingBasics

/-!
# Completing a square submatching

The upper-bound assignment LP in Section 4 has row and column sums at most
one. This module completes such a matrix to a doubly stochastic matrix
without decreasing any entry. The completion uses the product of its row
and column deficits; it is a mathematical existence construction for the
common-improvement dual proof, not the integral copied-item algorithm.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Nonnegative square matrices with row and column masses at most one. -/
def IsSubmatching {A : ℕ} (y : Fin A → Fin A → ℝ) : Prop :=
  (∀ i g, 0 ≤ y i g) ∧
  (∀ i, (∑ g : Fin A, y i g) ≤ 1) ∧
  (∀ g, (∑ i : Fin A, y i g) ≤ 1)

def rowDeficit {A : ℕ} (y : Fin A → Fin A → ℝ) (i : Fin A) : ℝ :=
  1 - ∑ g : Fin A, y i g

def columnDeficit {A : ℕ} (y : Fin A → Fin A → ℝ) (g : Fin A) : ℝ :=
  1 - ∑ i : Fin A, y i g

theorem rowDeficit_nonneg {A : ℕ} {y : Fin A → Fin A → ℝ}
    (hy : IsSubmatching y) (i : Fin A) : 0 ≤ rowDeficit y i := by
  unfold rowDeficit
  linarith [hy.2.1 i]

theorem columnDeficit_nonneg {A : ℕ} {y : Fin A → Fin A → ℝ}
    (hy : IsSubmatching y) (g : Fin A) : 0 ≤ columnDeficit y g := by
  unfold columnDeficit
  linarith [hy.2.2 g]

/-- Total missing row mass equals total missing column mass. -/
theorem sum_rowDeficit_eq_sum_columnDeficit {A : ℕ}
    (y : Fin A → Fin A → ℝ) :
    (∑ i : Fin A, rowDeficit y i) =
      ∑ g : Fin A, columnDeficit y g := by
  calc
    (∑ i : Fin A, rowDeficit y i) =
        (A : ℝ) - ∑ i : Fin A, ∑ g : Fin A, y i g := by
          simp [rowDeficit, Finset.sum_sub_distrib]
    _ = (A : ℝ) - ∑ g : Fin A, ∑ i : Fin A, y i g := by
          rw [Finset.sum_comm]
    _ = ∑ g : Fin A, columnDeficit y g := by
          simp [columnDeficit, Finset.sum_sub_distrib]


/-- Any square submatching can be completed entrywise to a doubly
stochastic allocation. When the total deficit is positive, a rank-one
correction pairs row and column deficits. -/
theorem exists_matchingCompletion {A : ℕ}
    (y : Fin A → Fin A → ℝ) (hy : IsSubmatching y) :
    ∃ z : Fin A → Fin A → ℝ,
      IsMatchingFractional z ∧ ∀ i g, y i g ≤ z i g := by
  let S : ℝ := ∑ i : Fin A, rowDeficit y i
  have hSnonneg : 0 ≤ S :=
    Finset.sum_nonneg (fun i _ => rowDeficit_nonneg hy i)
  rcases lt_or_eq_of_le hSnonneg with hSpos | hSzero
  · let z : Fin A → Fin A → ℝ :=
      fun i g => y i g + rowDeficit y i * columnDeficit y g / S
    have hSzero' : S ≠ 0 := ne_of_gt hSpos
    have hcolsum : (∑ g : Fin A, columnDeficit y g) = S :=
      (sum_rowDeficit_eq_sum_columnDeficit y).symm
    have hcorr_row (i : Fin A) :
        (∑ g : Fin A, rowDeficit y i * columnDeficit y g / S) =
          rowDeficit y i := by
      calc
        (∑ g : Fin A, rowDeficit y i * columnDeficit y g / S) =
            (rowDeficit y i * (∑ g : Fin A, columnDeficit y g)) / S := by
              rw [← Finset.sum_div, Finset.mul_sum]
        _ = rowDeficit y i := by
              rw [hcolsum]
              field_simp
    have hcorr_col (g : Fin A) :
        (∑ i : Fin A, rowDeficit y i * columnDeficit y g / S) =
          columnDeficit y g := by
      calc
        (∑ i : Fin A, rowDeficit y i * columnDeficit y g / S) =
            ((∑ i : Fin A, rowDeficit y i) * columnDeficit y g) / S := by
              rw [← Finset.sum_div, Finset.sum_mul]
        _ = columnDeficit y g := by
              change S * columnDeficit y g / S = _
              field_simp
    refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i g
      have hcorr : 0 ≤ rowDeficit y i * columnDeficit y g / S :=
        div_nonneg (mul_nonneg (rowDeficit_nonneg hy i)
          (columnDeficit_nonneg hy g)) (le_of_lt hSpos)
      exact add_nonneg (hy.1 i g) hcorr
    · intro i
      calc
        (∑ g : Fin A, z i g) =
            (∑ g : Fin A, y i g) +
              ∑ g : Fin A, rowDeficit y i * columnDeficit y g / S := by
                simp [z, Finset.sum_add_distrib]
        _ = 1 := by
          rw [hcorr_row]
          unfold rowDeficit
          ring
    · intro g
      calc
        (∑ i : Fin A, z i g) =
            (∑ i : Fin A, y i g) +
              ∑ i : Fin A, rowDeficit y i * columnDeficit y g / S := by
                simp [z, Finset.sum_add_distrib]
        _ = 1 := by
          rw [hcorr_col]
          unfold columnDeficit
          ring
    · intro i g
      exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (rowDeficit_nonneg hy i)
          (columnDeficit_nonneg hy g)) (le_of_lt hSpos))
  · have hS : S = 0 := hSzero.symm
    have hrowzero (i : Fin A) : rowDeficit y i = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => rowDeficit_nonneg hy j)).mp hS
      exact Finset.mem_univ i
    have hcolsum : (∑ g : Fin A, columnDeficit y g) = 0 := by
      rw [← sum_rowDeficit_eq_sum_columnDeficit y]
      exact hS
    have hcolzero (g : Fin A) : columnDeficit y g = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => columnDeficit_nonneg hy j)).mp hcolsum
      exact Finset.mem_univ g
    refine ⟨y, ⟨hy.1, ?_, ?_⟩, ?_⟩
    · intro i
      have hi := hrowzero i
      unfold rowDeficit at hi
      linarith
    · intro g
      have hg := hcolzero g
      unfold columnDeficit at hg
      linarith
    · intro i g
      exact le_rfl


/-- For nonnegative utilities, completing a submatching cannot decrease any
agent's own utility. -/
theorem crossValue_mono_of_entrywise_le {A : ℕ}
    (w y z : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g)
    (hyz : ∀ i g, y i g ≤ z i g) (i : Fin A) :
    crossValue w y i i ≤ crossValue w z i i := by
  unfold crossValue
  apply Finset.sum_le_sum
  intro g _
  exact mul_le_mul_of_nonneg_right (hyz i g) (hw i g)


end FairDivision.FE.Hardness
