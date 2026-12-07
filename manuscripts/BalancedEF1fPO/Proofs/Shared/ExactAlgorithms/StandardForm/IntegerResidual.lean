import FairDivision.Computation.Optimization.Prices.FairnessResidual

/-!
# Integer fairness extraction for the FE fixed-agent algorithm

After clearing denominators, all original singleton values are integers.
The manuscript's private-zero comparison extrema and capped residual are
then integer-valued. A residual strictly below one is nonpositive.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

private theorem inf'_int_cast {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (u : ι → ℤ) :
    ∃ z : ℤ, S.inf' hS (fun i => (u i : ℝ)) = (z : ℝ) := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' hS (fun i => (u i : ℝ))
  exact ⟨u i, hi⟩

private theorem sup'_int_cast {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (u : ι → ℤ) :
    ∃ z : ℤ, S.sup' hS (fun i => (u i : ℝ)) = (z : ℝ) := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' hS (fun i => (u i : ℝ))
  exact ⟨u i, hi⟩

private theorem additiveValue_int_cast {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (i : Fin n) (B : Finset (Fin m)) :
    ∃ z : ℤ,
      additiveValue (fun i g => (v i g : ℝ)) i B = (z : ℝ) := by
  refine ⟨∑ g ∈ B, v i g, ?_⟩
  simp [additiveValue]

private theorem comparisonMin_int_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℤ) (A : BalancedAllocation n m) (i : Fin n) :
    ∃ z : ℤ,
      comparisonMin hn hmn (fun g => (u g : ℝ)) A i = (z : ℝ) := by
  unfold comparisonMin
  dsimp
  split_ifs with h
  · let X := bundle A.1 i
    have hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
    obtain ⟨z, hz⟩ := inf'_int_cast X hX u
    refine ⟨min z 0, ?_⟩
    simp only [Int.cast_min, Int.cast_zero]
    change min (X.inf' hX (fun g => (u g : ℝ))) 0 = min (z : ℝ) 0
    rw [hz]
  · let X := bundle A.1 i
    have hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
    exact inf'_int_cast X hX u

private theorem comparisonMax_int_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℤ) (A : BalancedAllocation n m) (i : Fin n) :
    ∃ z : ℤ,
      comparisonMax hn hmn (fun g => (u g : ℝ)) A i = (z : ℝ) := by
  unfold comparisonMax
  dsimp
  split_ifs with h
  · let X := bundle A.1 i
    have hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
    obtain ⟨z, hz⟩ := sup'_int_cast X hX u
    refine ⟨max z 0, ?_⟩
    simp only [Int.cast_max, Int.cast_zero]
    change max (X.sup' hX (fun g => (u g : ℝ))) 0 = max (z : ℝ) 0
    rw [hz]
  · let X := bundle A.1 i
    have hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
    exact sup'_int_cast X hX u

/-- The fairness residual of an integer-valued instance is an integer. -/
theorem fairnessResidual_int_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    ∃ z : ℤ,
      fairnessResidual hn hmn (fun i g => (v i g : ℝ)) A i j = (z : ℝ) := by
  obtain ⟨a, ha⟩ := additiveValue_int_cast v i (bundle A.1 j)
  obtain ⟨b, hb⟩ := additiveValue_int_cast v i (bundle A.1 i)
  obtain ⟨c, hc⟩ := comparisonMin_int_cast hn hmn (v i) A i
  obtain ⟨d, hd⟩ := comparisonMax_int_cast hn hmn (v i) A j
  refine ⟨min (a - b) (a - b + c - d), ?_⟩
  unfold fairnessResidual rawEnvy
  simp only [ha, hb, hc, hd, Int.cast_sub, Int.cast_add,
    Int.cast_min]

/-- The discrete final step used after bounding the original residual by
strictly less than one. -/
theorem integer_fairnessResidual_nonpos_of_lt_one {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ)
    (A : BalancedAllocation n m) (i j : Fin n)
    (hlt : fairnessResidual hn hmn
      (fun i g => (v i g : ℝ)) A i j < 1) :
    fairnessResidual hn hmn
      (fun i g => (v i g : ℝ)) A i j ≤ 0 := by
  obtain ⟨z, hz⟩ := fairnessResidual_int_cast hn hmn v A i j
  rw [hz] at hlt ⊢
  have hzlt : z < 1 := by exact_mod_cast hlt
  have hzle : z ≤ 0 := by omega
  exact_mod_cast hzle

end FairDivision.FE
