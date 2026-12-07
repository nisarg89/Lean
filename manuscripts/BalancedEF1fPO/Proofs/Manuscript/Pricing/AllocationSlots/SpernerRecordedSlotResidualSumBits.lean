import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotResidualBits

/-!
# Input-height bound for selected shifted-flow residual sums

Once the positive-part branch is fixed, every divergence row sums a subset of
capped fairness residuals. The existing exact integer-residual scaling uses
the same valuation-table denominator for every term. Thus even an arbitrary
selected subset of ordered residuals has polynomial canonical bit length,
uniformly over the fixed allocation and branch choices.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A finite selection of capped residuals from a fixed balanced allocation. -/
def spernerSelectedResidualSum {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (A : BalancedAllocation n m)
    (left right : Fin n → Fin n) (s : Finset (Fin n)) : ℚ :=
  ∑ j ∈ s, rationalFairnessResidual hn hmn v A (left j) (right j)

/-- Every selected residual sum has the same table denominator. -/
theorem spernerSelectedResidualSum_eq_integer_div {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (A : BalancedAllocation n m)
    (left right : Fin n → Fin n) (s : Finset (Fin n)) :
    spernerSelectedResidualSum hn hmn v A left right s =
      ((∑ j ∈ s,
        integerFairnessResidual hn hmn (rationalTableNum v) A
          (left j) (right j) : ℤ) : ℚ) /
        (rationalTableDen v : ℚ) := by
  unfold spernerSelectedResidualSum
  simp_rw [rationalFairnessResidual_eq_integer_div_tableDen
    hn hmn v A]
  push_cast
  rw [Finset.sum_div]

/-- A branch-selected sum of up to `n` fairness residuals has polynomial
input height. This covers both incoming and outgoing branch families. -/
theorem sparseRatBits_spernerSelectedResidualSum_le_inputBits
    {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (A : BalancedAllocation n m)
    (left right : Fin n → Fin n) (s : Finset (Fin n)) :
    sparseRatBits (spernerSelectedResidualSum
      hn hmn v A left right s) ≤
      Nat.size n + Nat.size (2 * m + 2) + 2 +
        3 * rationalTableInputBits v := by
  let z : ℤ := ∑ j ∈ s,
    integerFairnessResidual hn hmn (rationalTableNum v) A
      (left j) (right j)
  let D : ℕ := rationalTableDen v
  have hraw :
      sparseRatBits (spernerSelectedResidualSum
        hn hmn v A left right s) ≤
        Nat.size z.natAbs + Nat.size D := by
    exact rational_num_den_size_le_raw
      (spernerSelectedResidualSum hn hmn v A left right s)
      z D (rationalTableDen_pos v)
      (spernerSelectedResidualSum_eq_integer_div
        hn hmn v A left right s)
  have hz : z.natAbs ≤
      n * ((2 * m + 2) * rationalTableValueBound v) := by
    exact integerFiniteSum_natAbs_le
      (fun j => integerFairnessResidual hn hmn
        (rationalTableNum v) A (left j) (right j))
      s ((2 * m + 2) * rationalTableValueBound v)
      (fun j => integerFairnessResidual_rationalTableNum_natAbs_le
        hn hmn v A (left j) (right j))
  have hzbits : Nat.size z.natAbs ≤
      Nat.size n + Nat.size (2 * m + 2) +
        Nat.size (rationalTableValueBound v) := by
    calc
      Nat.size z.natAbs ≤
          Nat.size (n * ((2 * m + 2) * rationalTableValueBound v)) :=
        Nat.size_le_size hz
      _ ≤ Nat.size n + Nat.size (2 * m + 2) +
          Nat.size (rationalTableValueBound v) := by
        have h1 := natSize_mul_le n
          ((2 * m + 2) * rationalTableValueBound v)
        have h2 := natSize_mul_le (2 * m + 2)
          (rationalTableValueBound v)
        omega
  have hB := natSize_rationalTableValueBound_le_inputBits v
  have hD := natSize_rationalTableDen_le_inputBits v
  dsimp only [D] at hraw
  omega

end FairDivision.FE
