import FairDivision.Computation.Optimization.Prices.FairnessResidual

/-!
# Fairness residual under an allowed pair of removals

A private zero marker represents choosing no removal from a short bundle.
The residual is bounded by the resulting target-minus-own utility gap for
any allowed own and target choices.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A removal is an item of the bundle, or `none` for a short bundle. -/
def IsAllowedRemoval {n m : ℕ}
    (A : BalancedAllocation n m) (i : Fin n) : Option (Fin m) → Prop
  | some g => g ∈ bundle A.1 i
  | none => m % n ≠ 0 ∧ (bundle A.1 i).card = m / n

/-- Value of an item removal, with `none` valued at zero. -/
def removalValue {m : ℕ} (u : Fin m → ℝ) : Option (Fin m) → ℝ :=
  fun o => o.elim 0 u

theorem comparisonMin_le_removalValue {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℝ) (A : BalancedAllocation n m) (i : Fin n)
    (c : Option (Fin m)) (hc : IsAllowedRemoval A i c) :
    comparisonMin hn hmn u A i ≤ removalValue u c := by
  cases c with
  | none =>
      obtain ⟨hmod, hcard⟩ := hc
      simp only [comparisonMin, hmod, hcard, ne_eq, true_and, ite_true,
        removalValue, Option.elim_none]
      exact min_le_right _ _
  | some g =>
      have hg : g ∈ bundle A.1 i := hc
      dsimp [comparisonMin, removalValue]
      split_ifs
      · exact (min_le_left _ _).trans (Finset.inf'_le u hg)
      · exact Finset.inf'_le u hg

theorem removalValue_le_comparisonMax {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℝ) (A : BalancedAllocation n m) (i : Fin n)
    (g : Option (Fin m)) (hg : IsAllowedRemoval A i g) :
    removalValue u g ≤ comparisonMax hn hmn u A i := by
  cases g with
  | none =>
      obtain ⟨hmod, hcard⟩ := hg
      simp only [comparisonMax, hmod, hcard, ne_eq, true_and, ite_true,
        removalValue, Option.elim_none]
      exact le_max_right _ _
  | some g =>
      have hgi : g ∈ bundle A.1 i := hg
      dsimp [comparisonMax, removalValue]
      split_ifs
      · exact (Finset.le_sup' u hgi).trans (le_max_left _ _)
      · exact Finset.le_sup' u hgi

/-- Any allowed own and target removals bound the capped residual. -/
theorem fairnessResidual_le_removal_gap {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (A : BalancedAllocation n m)
    (i j : Fin n) (c g : Option (Fin m))
    (hc : IsAllowedRemoval A i c)
    (hg : IsAllowedRemoval A j g) :
    fairnessResidual hn hmn v A i j ≤
      (additiveValue v i (bundle A.1 j) - removalValue (v i) g) -
        (additiveValue v i (bundle A.1 i) - removalValue (v i) c) := by
  have hmin := comparisonMin_le_removalValue hn hmn (v i) A i c hc
  have hmax := removalValue_le_comparisonMax hn hmn (v i) A j g hg
  have hres : fairnessResidual hn hmn v A i j ≤
      rawEnvy v A.1 i j + comparisonMin hn hmn (v i) A i -
        comparisonMax hn hmn (v i) A j := by
    unfold fairnessResidual
    exact min_le_right _ _
  unfold rawEnvy at hres
  linarith

end FairDivision.Optimization
