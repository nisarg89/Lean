import FairDivision.Computation.Optimization.Prices.PositiveWeightsBalanced
import ArithmeticPrograms.LinearProgramming.TightDualCertificate
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSignWithWeakBounds

/-!
# Rational owner-score certificates for balanced fractional efficiency

The real owner-adjusted-score characterization has rational coefficients
when item values are rational. The finite sign-pattern transfer provides a
rational strictly positive weight vector and rational row potentials. This
is the arithmetic completeness bridge for an optional fixed-dimensional
fPO test. A costed executable search is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Comparison rows plus only the row-sign inequalities actually required
by this balanced integral allocation. -/
abbrev OwnerScoreRow {n m : ℕ} (A : Allocation n m) :=
  (Fin n × Fin m) ⊕
    ({i : Fin n // rowExtra A i = 0} ⊕
      {i : Fin n // rowExtra A i = 1})

/-- Coefficients of the positive-weight sign constraints. The columns are
agent welfare weights followed by agent row potentials. -/
def ownerPositiveCoeff (n : ℕ) (i : Fin n) :
    (Fin n ⊕ Fin n) → ℚ
  | .inl j => if j = i then 1 else 0
  | .inr _ => 0

/-- Each row is a homogeneous rational inequality in just `2n` variables.
The comparison row says that an item's owner has greatest adjusted score. -/
def ownerScoreCoeff {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) : OwnerScoreRow A → (Fin n ⊕ Fin n) → ℚ
  | .inl (i, g), .inl j =>
      (if j = A g then v (A g) g else 0) -
        (if j = i then v i g else 0)
  | .inl (i, g), .inr j =>
      (if j = i then 1 else 0) -
        (if j = A g then 1 else 0)
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl i), .inr j => if j = i.1 then -1 else 0
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr i), .inr j => if j = i.1 then 1 else 0

private theorem positive_eval_real {n : ℕ} (i : Fin n)
    (z : (Fin n ⊕ Fin n) → ℝ) :
    (∑ c : Fin n ⊕ Fin n,
      (ownerPositiveCoeff n i c : ℝ) * z c) = z (.inl i) := by
  simp [ownerPositiveCoeff, Fintype.sum_sum_type, apply_ite, ite_mul,
    Fintype.sum_ite_eq']

private theorem score_eval_real {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (i : Fin n) (g : Fin m)
    (z : (Fin n ⊕ Fin n) → ℝ) :
    (∑ c : Fin n ⊕ Fin n,
      (ownerScoreCoeff v A (.inl (i, g)) c : ℝ) * z c) =
      z (.inl (A g)) * (v (A g) g : ℝ) - z (.inr (A g)) -
        (z (.inl i) * (v i g : ℝ) - z (.inr i)) := by
  simp only [ownerScoreCoeff, Fintype.sum_sum_type, Rat.cast_sub, sub_mul,
    Finset.sum_sub_distrib]
  simp [apply_ite, ite_mul, Fintype.sum_ite_eq'] <;> ring

private theorem short_eval_real {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (i : {i : Fin n // rowExtra A i = 0})
    (z : (Fin n ⊕ Fin n) → ℝ) :
    (∑ c : Fin n ⊕ Fin n,
      (ownerScoreCoeff v A (.inr (.inl i)) c : ℝ) * z c) =
      -z (.inr i.1) := by
  simp only [ownerScoreCoeff, Fintype.sum_sum_type]
  simp [apply_ite, ite_mul, Fintype.sum_ite_eq']

private theorem long_eval_real {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (i : {i : Fin n // rowExtra A i = 1})
    (z : (Fin n ⊕ Fin n) → ℝ) :
    (∑ c : Fin n ⊕ Fin n,
      (ownerScoreCoeff v A (.inr (.inr i)) c : ℝ) * z c) =
      z (.inr i.1) := by
  simp only [ownerScoreCoeff, Fintype.sum_sum_type]
  simp [apply_ite, ite_mul, Fintype.sum_ite_eq']

/-- Every balanced constrained-fPO allocation for rational values has a
rational positive-weight owner-score certificate. -/
theorem exists_rational_owner_score_dual_of_fPO {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hfpo : IsConstrainedFPO (fun i g => (v i g : ℝ)) A) :
    ∃ α ξ : Fin n → ℚ,
      (∀ i, 0 < α i) ∧
      (∀ i g,
        α i * v i g - ξ i ≤
          α (A g) * v (A g) g - ξ (A g)) ∧
      (∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0) ∧
      (∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i) := by
  classical
  obtain ⟨α, ξ, hα, hmax, hshort, hlong⟩ :=
    exists_owner_adjusted_score_dual_of_balanced_fPO
      hn (fun i g => (v i g : ℝ)) A hA hfpo
  let z : (Fin n ⊕ Fin n) → ℝ
    | .inl i => α i
    | .inr i => ξ i
  have hpositive : ∀ i : Fin n,
      HoldsSign .gt
        (∑ c : Fin n ⊕ Fin n,
          (ownerPositiveCoeff n i c : ℝ) * z c) := by
    intro i
    rw [positive_eval_real]
    exact hα i
  have hweak : ∀ row : OwnerScoreRow A,
      (0 : ℝ) ≤
        ∑ c : Fin n ⊕ Fin n,
          (ownerScoreCoeff v A row c : ℝ) * z c := by
    intro row
    rcases row with ⟨i, g⟩ | i | i
    · rw [score_eval_real]
      dsimp [z]
      linarith [hmax i g]
    · rw [short_eval_real]
      exact neg_nonneg.mpr (hshort i.1 i.2)
    · rw [long_eval_real]
      exact hlong i.1 i.2
  obtain ⟨y, hypos, hyweak⟩ :=
    exists_rational_sign_pattern_with_weak_bounds_finite
      (ownerPositiveCoeff n) (fun _ : Fin n => Ordering.gt)
      (ownerScoreCoeff v A) (fun _ : OwnerScoreRow A => (0 : ℚ))
      z hpositive (by simpa using hweak)
  let β : Fin n → ℚ := fun i => y (.inl i)
  let ζ : Fin n → ℚ := fun i => y (.inr i)
  refine ⟨β, ζ, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := hypos i
    simp only [HoldsSign] at hi
    have heval :
        (∑ c : Fin n ⊕ Fin n,
          ownerPositiveCoeff n i c * y c) = β i := by
      simp [ownerPositiveCoeff, β, Fintype.sum_sum_type,
        ite_mul, Fintype.sum_ite_eq']
    rw [heval] at hi
    exact_mod_cast hi
  · intro i g
    have h := hyweak (.inl (i, g))
    have heval :
        (∑ c : Fin n ⊕ Fin n,
          ownerScoreCoeff v A (.inl (i, g)) c * y c) =
        β (A g) * v (A g) g - ζ (A g) -
          (β i * v i g - ζ i) := by
      simp only [ownerScoreCoeff, Fintype.sum_sum_type, sub_mul,
        Finset.sum_sub_distrib]
      simp [β, ζ, ite_mul, Fintype.sum_ite_eq'] <;> ring
    rw [heval] at h
    linarith
  · intro i hi
    have h := hyweak (.inr (.inl (⟨i, hi⟩ :
      {j : Fin n // rowExtra A j = 0})))
    have heval :
        (∑ c : Fin n ⊕ Fin n,
          ownerScoreCoeff v A (.inr (.inl
            (⟨i, hi⟩ : {j : Fin n // rowExtra A j = 0}))) c * y c) =
          -ζ i := by
      simp [ownerScoreCoeff, ζ, Fintype.sum_sum_type,
        ite_mul, Fintype.sum_ite_eq']
    rw [heval] at h
    linarith
  · intro i hi
    have h := hyweak (.inr (.inr (⟨i, hi⟩ :
      {j : Fin n // rowExtra A j = 1})))
    have heval :
        (∑ c : Fin n ⊕ Fin n,
          ownerScoreCoeff v A (.inr (.inr
            (⟨i, hi⟩ : {j : Fin n // rowExtra A j = 1}))) c * y c) =
          ζ i := by
      simp [ownerScoreCoeff, ζ, Fintype.sum_sum_type,
        ite_mul, Fintype.sum_ite_eq']
    rw [heval] at h
    exact h

end FairDivision.FE
