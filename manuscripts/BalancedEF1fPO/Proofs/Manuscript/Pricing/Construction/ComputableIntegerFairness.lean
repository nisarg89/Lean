import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.IntegerResidual

/-!
# Executable original-value fairness test

For the fixed-agent candidate search, the manuscript evaluates the capped
fairness residual on an integer valuation table. Finite integer minima,
maxima, and sums give a total Boolean test. The cast theorem identifies
this test with the real residual used by the final mathematical theorem.
The bit-operation charge for this loop is a separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Integer version of the private-zero minimum. -/
def integerComparisonMin {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℤ) (A : BalancedAllocation n m) (i : Fin n) : ℤ :=
  let X := bundle A.1 i
  let hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  if m % n ≠ 0 ∧ X.card = m / n then min (X.inf' hX u) 0
  else X.inf' hX u

/-- Integer version of the private-zero maximum. -/
def integerComparisonMax {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℤ) (A : BalancedAllocation n m) (i : Fin n) : ℤ :=
  let X := bundle A.1 i
  let hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  if m % n ≠ 0 ∧ X.card = m / n then max (X.sup' hX u) 0
  else X.sup' hX u

/-- Integer raw envy gap for an ordered pair. -/
def integerRawEnvy {n m : ℕ} (v : Fin n → Fin m → ℤ)
    (A : Allocation n m) (i j : Fin n) : ℤ :=
  (∑ g ∈ bundle A j, v i g) - (∑ g ∈ bundle A i, v i g)

/-- Integer capped residual, matching the manuscript's `f_ij`. -/
def integerFairnessResidual {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ)
    (A : BalancedAllocation n m) (i j : Fin n) : ℤ :=
  min (integerRawEnvy v A.1 i j)
    (integerRawEnvy v A.1 i j +
      integerComparisonMin hn hmn (v i) A i -
      integerComparisonMax hn hmn (v i) A j)

/-- The integer minimum casts to the real comparison minimum. -/
theorem integerComparisonMin_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℤ) (A : BalancedAllocation n m) (i : Fin n) :
    (integerComparisonMin hn hmn u A i : ℝ) =
      comparisonMin hn hmn (fun g => (u g : ℝ)) A i := by
  unfold integerComparisonMin comparisonMin
  dsimp
  split_ifs with h
  · simp only [Int.cast_min, Int.cast_zero]
    congr 1
    exact Finset.apply_inf'_eq_inf'_comp _ (fun z : ℤ => (z : ℝ)) (by intro x y; exact Int.cast_min)
  · exact Finset.apply_inf'_eq_inf'_comp _ (fun z : ℤ => (z : ℝ)) (by intro x y; exact Int.cast_min)

/-- The integer maximum casts to the real comparison maximum. -/
theorem integerComparisonMax_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℤ) (A : BalancedAllocation n m) (i : Fin n) :
    (integerComparisonMax hn hmn u A i : ℝ) =
      comparisonMax hn hmn (fun g => (u g : ℝ)) A i := by
  unfold integerComparisonMax comparisonMax
  dsimp
  split_ifs with h
  · simp only [Int.cast_max, Int.cast_zero]
    congr 1
    exact Finset.apply_sup'_eq_sup'_comp _ (fun z : ℤ => (z : ℝ)) (by intro x y; exact Int.cast_max)
  · exact Finset.apply_sup'_eq_sup'_comp _ (fun z : ℤ => (z : ℝ)) (by intro x y; exact Int.cast_max)

/-- The integer residual casts exactly to the real residual. -/
theorem integerFairnessResidual_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    (integerFairnessResidual hn hmn v A i j : ℝ) =
      fairnessResidual hn hmn (fun a g => (v a g : ℝ)) A i j := by
  have hraw (a b : Fin n) :
      (integerRawEnvy v A.1 a b : ℝ) =
        rawEnvy (fun x g => (v x g : ℝ)) A.1 a b := by
    simp [integerRawEnvy, rawEnvy, additiveValue]
  unfold integerFairnessResidual fairnessResidual
  simp only [Int.cast_min, Int.cast_add, Int.cast_sub,
    hraw, integerComparisonMin_cast, integerComparisonMax_cast]

/-- A total finite-integer test for all ordered-pair residuals. -/
def integerFairnessTest {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ)
    (A : BalancedAllocation n m) : Bool :=
  decide (∀ i j : Fin n, integerFairnessResidual hn hmn v A i j ≤ 0)

/-- The executable test accepts exactly the allocations satisfying the
original-value fairness criterion used in the final theorem. -/
theorem integerFairnessTest_eq_true_iff {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ)
    (A : BalancedAllocation n m) :
    integerFairnessTest hn hmn v A = true ↔
      ∀ i j : Fin n,
        fairnessResidual hn hmn
          (fun a g => (v a g : ℝ)) A i j ≤ 0 := by
  simp only [integerFairnessTest, decide_eq_true_eq]
  constructor
  · intro h i j
    rw [← integerFairnessResidual_cast hn hmn v A i j]
    exact_mod_cast (h i j)
  · intro h i j
    have hi := h i j
    rw [← integerFairnessResidual_cast hn hmn v A i j] at hi
    exact_mod_cast hi

end FairDivision.FE
