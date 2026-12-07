import FairDivision.Computation.Optimization.Flow.ResidualDeletion

/-!
# From nonpositive fairness residuals to EF[1,1]

The raw-envy branch needs no deletion. In the corrected branch, the finite
comparison extrema have explicit optional singleton deletions, and the
residual inequality is exactly the desired utility comparison.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A nonpositive capped residual gives EF[1,1] for one ordered pair. -/
theorem ef11_pair_of_fairnessResidual_nonpos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n)
    (hres : fairnessResidual hn hmn v A i j ≤ 0) :
    ∃ C G : Finset (Fin m),
      CanDeleteOne C (bundle A.1 i) ∧
      CanDeleteOne G (bundle A.1 j) ∧
      additiveValue v i (bundle A.1 i \ C) ≥
        additiveValue v i (bundle A.1 j \ G) := by
  let e := rawEnvy v A.1 i j
  let t := e + comparisonMin hn hmn (v i) A i -
    comparisonMax hn hmn (v i) A j
  by_cases he : e ≤ t
  · have he0 : e ≤ 0 := by
      change min e t ≤ 0 at hres
      rw [min_eq_left he] at hres
      exact hres
    refine ⟨∅, ∅, ?_, ?_, ?_⟩
    · simp [CanDeleteOne]
    · simp [CanDeleteOne]
    · simp only [Finset.sdiff_empty]
      unfold e rawEnvy at he0
      linarith
  · have ht0 : t ≤ 0 := by
      have hte : t ≤ e := le_of_lt (lt_of_not_ge he)
      change min e t ≤ 0 at hres
      rw [min_eq_right hte] at hres
      exact hres
    obtain ⟨C, hC, hCval⟩ :=
      comparisonMin_delete hn hmn (v i) A i
    obtain ⟨G, hG, hGval⟩ :=
      comparisonMax_delete hn hmn (v i) A j
    change additiveValue v i (bundle A.1 i \ C) =
      additiveValue v i (bundle A.1 i) -
        comparisonMin hn hmn (v i) A i at hCval
    change additiveValue v i (bundle A.1 j \ G) =
      additiveValue v i (bundle A.1 j) -
        comparisonMax hn hmn (v i) A j at hGval
    refine ⟨C, G, hC, hG, ?_⟩
    unfold t e rawEnvy at ht0
    linarith

/-- Nonpositive residuals for all ordered pairs imply EF[1,1]. -/
theorem ef11_of_fairnessResidual_nonpos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m)
    (hres : ∀ i j : Fin n, fairnessResidual hn hmn v A i j ≤ 0) :
    IsEF11 (additiveAsBundleValue v) A.1 := by
  intro i j
  exact ef11_pair_of_fairnessResidual_nonpos hn hmn v A i j (hres i j)

end FairDivision.Optimization
