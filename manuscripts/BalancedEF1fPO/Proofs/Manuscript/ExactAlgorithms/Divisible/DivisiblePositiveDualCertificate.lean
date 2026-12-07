import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePositiveDualSystem

/-!
# A failed positive-dual system yields a feasible tangent flow

The rows of the finite theorem of alternatives have a direct interpretation:
upper dual multipliers add mass to agent-item pairs, while reverse tight-edge
multipliers remove mass only where the original allocation is positive.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Multiplier of an upper dual row. -/
def divisibleUpperMultiplier {n m : ℕ}
    (u : DivisibleDualRow n m → ℝ) (i : Fin n) (g : Fin m) : ℝ :=
  u (.inr (.inl (i, g)))

/-- Multiplier of a reverse tight-edge row, zero on a missing edge. -/
noncomputable def divisibleReverseMultiplier {n m : ℕ}
    (x : Fin n → Fin m → ℝ)
    (u : DivisibleDualRow n m → ℝ) (i : Fin n) (g : Fin m) : ℝ :=
  if x i g = 0 then 0 else u (.inr (.inr (i, g)))

/-- The signed flow encoded by a Farkas infeasibility certificate. -/
noncomputable def divisibleCertificateDirection {n m : ℕ}
    (x : Fin n → Fin m → ℝ)
    (u : DivisibleDualRow n m → ℝ) (i : Fin n) (g : Fin m) : ℝ :=
  divisibleUpperMultiplier u i g - divisibleReverseMultiplier x u i g

/-- A certificate direction can only gain mass at absent coordinates. -/
theorem divisibleCertificateDirection_nonneg_of_zero {n m : ℕ}
    (x : Fin n → Fin m → ℝ)
    (u : DivisibleDualRow n m → ℝ)
    (hu : ∀ row, 0 ≤ u row)
    (i : Fin n) (g : Fin m) (hx : x i g = 0) :
    0 ≤ divisibleCertificateDirection x u i g := by
  simp [divisibleCertificateDirection, divisibleReverseMultiplier,
    divisibleUpperMultiplier, hx, hu]

private theorem diag_sum_fst {n m : ℕ} (f : Fin n → Fin m → ℝ)
    (i : Fin n) :
    (∑ a : Fin n, ∑ g : Fin m, if a = i then f a g else 0) =
      ∑ g : Fin m, f i g := by
  classical
  rw [Finset.sum_comm]
  simp

private theorem diag_sum_snd {n m : ℕ} (f : Fin n → Fin m → ℝ)
    (g : Fin m) :
    (∑ a : Fin n, ∑ h : Fin m, if h = g then f a h else 0) =
      ∑ a : Fin n, f a g := by
  classical
  simp

private theorem reverse_diag_sum_fst {n m : ℕ}
    (x f : Fin n → Fin m → ℝ) (i : Fin n) :
    (∑ a : Fin n, ∑ g : Fin m,
      if x a g = 0 then 0 else -(if a = i then f a g else 0)) =
      -(∑ g : Fin m, if x i g = 0 then 0 else f i g) := by
  classical
  calc
    _ = ∑ g : Fin m, ∑ a : Fin n,
          if a = i then -(if x a g = 0 then 0 else f a g) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = i
      · subst a
        by_cases hx : x i g = 0 <;> simp [hx]
      · simp [ha]
    _ = ∑ g : Fin m, -(if x i g = 0 then 0 else f i g) := by simp
    _ = _ := by rw [Finset.sum_neg_distrib]

private theorem reverse_diag_sum_snd {n m : ℕ}
    (x f : Fin n → Fin m → ℝ) (g : Fin m) :
    (∑ a : Fin n, ∑ h : Fin m,
      if x a h = 0 then 0 else -(if h = g then f a h else 0)) =
      -(∑ a : Fin n, if x a g = 0 then 0 else f a g) := by
  classical
  calc
    _ = ∑ a : Fin n, ∑ h : Fin m,
          if h = g then -(if x a h = 0 then 0 else f a h) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h = g
      · subst h
        by_cases hx : x a g = 0 <;> simp [hx]
      · simp [hh]
    _ = ∑ a : Fin n, -(if x a g = 0 then 0 else f a g) := by simp
    _ = _ := by rw [Finset.sum_neg_distrib]

/-- Every agent's row mass is conserved by the certificate flow. -/
theorem divisibleCertificateDirection_row_sum {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (u : DivisibleDualRow n m → ℝ)
    (hu : FiniteIsCertificate (divisiblePositiveDualA v x)
      (divisiblePositiveDualB (n := n) (m := m)) u)
    (i : Fin n) :
    (∑ g : Fin m, divisibleCertificateDirection x u i g) = 0 := by
  classical
  have hcol := hu.2.1 (.inr (.inl i))
  simp [divisiblePositiveDualA, divisibleDualUpperCoeff,
    divisibleCertificateDirection, divisibleUpperMultiplier,
    divisibleReverseMultiplier, Fintype.sum_sum_type,
    Fintype.sum_prod_type] at hcol ⊢
  simp only [diag_sum_fst, reverse_diag_sum_fst] at hcol
  simpa [Finset.sum_sub_distrib, sub_eq_add_neg] using hcol

/-- Every item's column mass is conserved by the certificate flow. -/
theorem divisibleCertificateDirection_column_sum {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (u : DivisibleDualRow n m → ℝ)
    (hu : FiniteIsCertificate (divisiblePositiveDualA v x)
      (divisiblePositiveDualB (n := n) (m := m)) u)
    (g : Fin m) :
    (∑ i : Fin n, divisibleCertificateDirection x u i g) = 0 := by
  classical
  have hcol := hu.2.1 (.inr (.inr g))
  simp [divisiblePositiveDualA, divisibleDualUpperCoeff,
    divisibleCertificateDirection, divisibleUpperMultiplier,
    divisibleReverseMultiplier, Fintype.sum_sum_type,
    Fintype.sum_prod_type] at hcol ⊢
  simp only [diag_sum_snd, reverse_diag_sum_snd] at hcol
  simpa [Finset.sum_sub_distrib, sub_eq_add_neg] using hcol

/-- The gain of agent `i` is its nonnegative positive-weight-row multiplier. -/
theorem divisibleCertificateDirection_value_gain {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (u : DivisibleDualRow n m → ℝ)
    (hu : FiniteIsCertificate (divisiblePositiveDualA v x)
      (divisiblePositiveDualB (n := n) (m := m)) u)
    (i : Fin n) :
    (∑ g : Fin m, divisibleCertificateDirection x u i g * v i g) =
      u (.inl i) := by
  classical
  have hcol := hu.2.1 (.inl i)
  simp [divisiblePositiveDualA, divisibleDualUpperCoeff,
    divisibleCertificateDirection, divisibleUpperMultiplier,
    divisibleReverseMultiplier, Fintype.sum_sum_type,
    Fintype.sum_prod_type] at hcol ⊢
  rw [reverse_diag_sum_fst] at hcol
  have hreverse :
      (∑ g : Fin m,
        if x i g = 0 then 0 else
          -(u (.inr (.inr (i, g))) * v i g)) =
      -(∑ g : Fin m,
        (if x i g = 0 then 0 else u (.inr (.inr (i, g)))) * v i g) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hx : x i g = 0 <;> simp [hx]
  rw [hreverse] at hcol
  simp only [sub_mul, Finset.sum_sub_distrib] at ⊢
  linarith

/-- Some agent has a strictly positive total utility gain. -/
theorem divisibleCertificateDirection_total_gain_pos {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (u : DivisibleDualRow n m → ℝ)
    (hu : FiniteIsCertificate (divisiblePositiveDualA v x)
      (divisiblePositiveDualB (n := n) (m := m)) u) :
    0 < ∑ i : Fin n, ∑ g : Fin m,
      divisibleCertificateDirection x u i g * v i g := by
  have hpositive := hu.2.2
  have hgain (i : Fin n) := divisibleCertificateDirection_value_gain v x u hu i
  simp [divisiblePositiveDualB, Fintype.sum_sum_type] at hpositive
  simpa only [hgain] using hpositive

end FairDivision.FE
