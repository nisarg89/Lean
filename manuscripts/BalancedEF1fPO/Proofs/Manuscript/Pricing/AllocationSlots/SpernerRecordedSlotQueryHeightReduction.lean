import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotQueryCoefficients

/-!
# Reduction of FE matrix height to zero/basis row evaluations

The query matrix is extracted by evaluating each affine row at zero and at
one coordinate basis vector. A polynomial height bound on these evaluations
therefore yields the augmented coefficient bound with one rational
subtraction. This isolates the remaining manuscript-specific arithmetic from
the generic matrix extraction.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The only continuous vectors used to extract an augmented row. -/
def spernerRecordedSlotQueryEvalPoint {n m : ℕ} :
    Option (SpernerRecordedSlotQueryVar n m) →
      (SpernerRecordedSlotQueryVar n m → ℚ)
  | none => fun _ => 0
  | some col => fun j => if j = col then 1 else 0

/-- Uniform input-height target for zero and basis row evaluations. It is
independent of the query weight and continuous witness. -/
def SpernerRecordedSlotQueryEvaluationHeight {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : Prop :=
  ∀ (T : SpernerRecordedSlotQueryTemplate n m)
    (row : SpernerRecordedSlotQueryRow n m)
    (col : Option (SpernerRecordedSlotQueryVar n m)),
    sparseRatBits
      (spernerRecordedSlotQueryRowAt T v rho eps lam M₀ row
        (spernerRecordedSlotQueryEvalPoint col)) ≤
      spernerRecordedSlotQueryEvalBudget
        v rho eps lam M₀ gamma delta

/-- One final subtraction converts the row-evaluation height theorem into
the concrete augmented-matrix coefficient-height theorem. -/
theorem spernerRecordedSlotQueryPolynomialHeight_of_evaluationHeight
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (h : SpernerRecordedSlotQueryEvaluationHeight
      v rho eps lam M₀ gamma delta) :
    SpernerRecordedSlotQueryPolynomialHeight
      v rho eps lam M₀ gamma delta := by
  intro T row col
  cases col with
  | none =>
      have h0 := h T row none
      unfold spernerRecordedSlotQueryEvalPoint at h0
      have hbudget :
          spernerRecordedSlotQueryEvalBudget
            v rho eps lam M₀ gamma delta ≤
          spernerRecordedSlotQueryBitBudget
            v rho eps lam M₀ gamma delta := by
        unfold spernerRecordedSlotQueryBitBudget
        omega
      simpa only [spernerRecordedSlotQueryAugmented,
        spernerRecordedSlotQueryConstant] using h0.trans hbudget
  | some j =>
      let a := spernerRecordedSlotQueryRowAt T v rho eps lam M₀ row
        (fun k => if k = j then 1 else 0)
      let b := spernerRecordedSlotQueryRowAt T v rho eps lam M₀ row
        (fun _ => 0)
      have ha : sparseRatBits a ≤
          spernerRecordedSlotQueryEvalBudget
            v rho eps lam M₀ gamma delta := by
        simpa [a, spernerRecordedSlotQueryEvalPoint] using h T row (some j)
      have hb : sparseRatBits b ≤
          spernerRecordedSlotQueryEvalBudget
            v rho eps lam M₀ gamma delta := by
        simpa [b, spernerRecordedSlotQueryEvalPoint] using h T row none
      have hneg : sparseRatBits (-b) = sparseRatBits b := by
        simp [sparseRatBits]
      have hadd := sparseRatAdd_bits a (-b)
      rw [hneg] at hadd
      change sparseRatBits (a - b) ≤
        spernerRecordedSlotQueryBitBudget
          v rho eps lam M₀ gamma delta
      rw [sub_eq_add_neg]
      unfold spernerRecordedSlotQueryBitBudget
      omega

end FairDivision.FE
