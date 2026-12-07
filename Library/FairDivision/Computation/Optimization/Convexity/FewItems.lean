import FairDivision.Computation.Optimization.Flow.IntegralOptimum

/-!
# FE existence when there are fewer items than agents

Every balanced bundle then has at most one item. Removing each compared
bundle entirely proves EF[1,1] for arbitrary valuations. Choosing an
integral optimum of positive weighted welfare supplies constrained fPO.
-/

set_option autoImplicit false

namespace FairDivision

/-- When there are fewer items than agents, every balanced bundle has
cardinality at most one. -/
theorem balanced_bundle_card_le_one_of_items_lt_agents {n m : ℕ}
    (hmn : m < n) (A : Allocation n m) (hA : IsBalanced A)
    (i : Fin n) : (bundle A i).card ≤ 1 := by
  have hr : m / n = 0 := Nat.div_eq_of_lt hmn
  have hu : upperSize n m ≤ 1 := by
    unfold upperSize
    rw [hr]
    split_ifs <;> omega
  rcases hA i with hshort | hlong
  · omega
  · omega

/-- Any balanced allocation with fewer items than agents is EF[1,1],
independently of the valuation signs or additivity. -/
theorem balanced_ef11_of_items_lt_agents {n m : ℕ}
    (hmn : m < n) (v : Fin n → Finset (Fin m) → ℝ)
    (A : Allocation n m) (hA : IsBalanced A) : IsEF11 v A := by
  intro i j
  refine ⟨bundle A i, bundle A j, ?_, ?_, ?_⟩
  · exact ⟨Finset.Subset.rfl,
      balanced_bundle_card_le_one_of_items_lt_agents hmn A hA i⟩
  · exact ⟨Finset.Subset.rfl,
      balanced_bundle_card_le_one_of_items_lt_agents hmn A hA j⟩
  · simp

/-- The FE headline result holds when `m < n`. -/
theorem balancedFairEfficient_of_items_lt_agents {n m : ℕ}
    (hn : 0 < n) (hmn : m < n)
    (v : Fin n → Fin m → ℝ) :
    ∃ A : Allocation n m,
      IsBalanced A ∧
      IsEF11 (additiveAsBundleValue v) A ∧
      IsConstrainedFPO v A ∧
      (n ∣ m → IsSwapEF v A) := by
  obtain ⟨A, hA, hfpo⟩ :=
    Optimization.exists_balanced_fpo_of_positive_weights hn v
      (fun _ => 1) (by intro i; norm_num)
  refine ⟨A, hA,
    balanced_ef11_of_items_lt_agents hmn _ A hA, hfpo, ?_⟩
  intro hdiv
  have hm0 : m = 0 := by
    by_contra hm
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hle : n ≤ m := Nat.le_of_dvd hmpos hdiv
    omega
  subst m
  intro i j
  left
  simp [additiveValue]

end FairDivision
