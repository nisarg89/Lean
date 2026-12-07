import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.IntegerResidual

/-!
# Executable fairness test for rational input

The input of Section 5 consists of binary-encoded rationals. This finite
rational-arithmetic test checks the manuscript's capped residual directly,
without relying on a particular choice of common denominator. Its cast theorem
connects the computed predicate to the real-valued fairness statement.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

private theorem cast_min_rat (x y : ℚ) :
    ((min x y : ℚ) : ℝ) = min (x : ℝ) (y : ℝ) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]

private theorem cast_max_rat (x y : ℚ) :
    ((max x y : ℚ) : ℝ) = max (x : ℝ) (y : ℝ) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
  · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]

/-- Rational private-zero minimum on the own bundle. -/
def rationalComparisonMin {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℚ) (A : BalancedAllocation n m) (i : Fin n) : ℚ :=
  let X := bundle A.1 i
  let hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  if m % n ≠ 0 ∧ X.card = m / n then min (X.inf' hX u) 0
  else X.inf' hX u

/-- Rational private-zero maximum on the other bundle. -/
def rationalComparisonMax {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℚ) (A : BalancedAllocation n m) (i : Fin n) : ℚ :=
  let X := bundle A.1 i
  let hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  if m % n ≠ 0 ∧ X.card = m / n then max (X.sup' hX u) 0
  else X.sup' hX u

/-- Rational raw envy gap for an ordered pair. -/
def rationalRawEnvy {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (i j : Fin n) : ℚ :=
  (∑ g ∈ bundle A j, v i g) - (∑ g ∈ bundle A i, v i g)

/-- Rational capped residual, matching the manuscript's `f_ij`. -/
def rationalFairnessResidual {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (i j : Fin n) : ℚ :=
  min (rationalRawEnvy v A.1 i j)
    (rationalRawEnvy v A.1 i j +
      rationalComparisonMin hn hmn (v i) A i -
      rationalComparisonMax hn hmn (v i) A j)

/-- Rational minima cast to the comparison minimum in the final statement. -/
theorem rationalComparisonMin_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℚ) (A : BalancedAllocation n m) (i : Fin n) :
    (rationalComparisonMin hn hmn u A i : ℝ) =
      comparisonMin hn hmn (fun g => (u g : ℝ)) A i := by
  unfold rationalComparisonMin comparisonMin
  dsimp
  split_ifs with h
  · rw [cast_min_rat]
    simp only [Rat.cast_zero]
    congr 1
    exact Finset.apply_inf'_eq_inf'_comp _ (fun z : ℚ => (z : ℝ))
      (by intro x y; exact cast_min_rat x y)
  · exact Finset.apply_inf'_eq_inf'_comp _ (fun z : ℚ => (z : ℝ))
      (by intro x y; exact cast_min_rat x y)

/-- Rational maxima cast to the comparison maximum in the final statement. -/
theorem rationalComparisonMax_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℚ) (A : BalancedAllocation n m) (i : Fin n) :
    (rationalComparisonMax hn hmn u A i : ℝ) =
      comparisonMax hn hmn (fun g => (u g : ℝ)) A i := by
  unfold rationalComparisonMax comparisonMax
  dsimp
  split_ifs with h
  · rw [cast_max_rat]
    simp only [Rat.cast_zero]
    congr 1
    exact Finset.apply_sup'_eq_sup'_comp _ (fun z : ℚ => (z : ℝ))
      (by intro x y; exact cast_max_rat x y)
  · exact Finset.apply_sup'_eq_sup'_comp _ (fun z : ℚ => (z : ℝ))
      (by intro x y; exact cast_max_rat x y)

/-- Rational capped residual equals the real-valued residual. -/
theorem rationalFairnessResidual_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    (rationalFairnessResidual hn hmn v A i j : ℝ) =
      fairnessResidual hn hmn (fun a g => (v a g : ℝ)) A i j := by
  have hraw (a b : Fin n) :
      (rationalRawEnvy v A.1 a b : ℝ) =
        rawEnvy (fun x g => (v x g : ℝ)) A.1 a b := by
    simp [rationalRawEnvy, rawEnvy, additiveValue]
  unfold rationalFairnessResidual fairnessResidual
  simp only [cast_min_rat, Rat.cast_add, Rat.cast_sub,
    hraw, rationalComparisonMin_cast, rationalComparisonMax_cast]

/-- A total finite-rational fairness test for all ordered agent pairs. -/
def rationalFairnessTest {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) : Bool :=
  decide (∀ i j : Fin n, rationalFairnessResidual hn hmn v A i j ≤ 0)

/-- The rational test accepts exactly the allocations satisfying fairness
for the input valuations interpreted as real numbers. -/
theorem rationalFairnessTest_eq_true_iff {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) :
    rationalFairnessTest hn hmn v A = true ↔
      ∀ i j : Fin n,
        fairnessResidual hn hmn
          (fun a g => (v a g : ℝ)) A i j ≤ 0 := by
  simp only [rationalFairnessTest, decide_eq_true_eq]
  constructor
  · intro h i j
    rw [← rationalFairnessResidual_cast hn hmn v A i j]
    exact_mod_cast (h i j)
  · intro h i j
    have hi := h i j
    rw [← rationalFairnessResidual_cast hn hmn v A i j] at hi
    exact_mod_cast hi

end FairDivision.FE
