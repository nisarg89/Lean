import FairDivision.Computation.Optimization.Prices.FairnessResidual
import ArithmeticPrograms.WordPrograms.UniformValueBound

/-!
# Instance-wide bounds for fairness residuals

The valuation-only L1 bound dominates every singleton and every bundle
value. It therefore bounds the raw envy gap by `2V` and the capped
one-from-each-bundle residual by `4V`, independently of bundle size.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem abs_item_le_L1 {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (i : Fin n) (g : Fin m) :
    |v i g| ≤ valueL1Bound v := by
  have hrow : |v i g| ≤ ∑ h : Fin m, |v i h| :=
    Finset.single_le_sum (fun h _ => abs_nonneg (v i h))
      (Finset.mem_univ g)
  have htotal : (∑ h : Fin m, |v i h|) ≤ valueL1Bound v := by
    unfold valueL1Bound
    exact Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun h _ => abs_nonneg (v j h)))
      (Finset.mem_univ i)
  exact hrow.trans htotal

/-- Every bundle value has absolute value at most the instance-wide L1
bound, regardless of its cardinality. -/
theorem abs_additiveValue_le_L1 {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (i : Fin n) (X : Finset (Fin m)) :
    |additiveValue v i X| ≤ valueL1Bound v := by
  have hsubset : X ⊆ (Finset.univ : Finset (Fin m)) := by simp
  have hrow : (∑ g ∈ X, |v i g|) ≤ ∑ g : Fin m, |v i g| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun g _ _ => abs_nonneg (v i g))
  have htotal : (∑ g : Fin m, |v i g|) ≤ valueL1Bound v := by
    unfold valueL1Bound
    exact Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun g _ => abs_nonneg (v j g)))
      (Finset.mem_univ i)
  unfold additiveValue
  exact (Finset.abs_sum_le_sum_abs (v i) X).trans (hrow.trans htotal)

private theorem inf_abs_le {m : ℕ} (u : Fin m → ℝ)
    (X : Finset (Fin m)) (hX : X.Nonempty)
    (V : ℝ) (hu : ∀ g ∈ X, |u g| ≤ V) :
    |X.inf' hX u| ≤ V := by
  obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_inf' hX u
  rw [heq]
  exact hu g hg

private theorem sup_abs_le {m : ℕ} (u : Fin m → ℝ)
    (X : Finset (Fin m)) (hX : X.Nonempty)
    (V : ℝ) (hu : ∀ g ∈ X, |u g| ≤ V) :
    |X.sup' hX u| ≤ V := by
  obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_sup' hX u
  rw [heq]
  exact hu g hg

/-- The private-zero minimum stays in the item-value range. -/
theorem comparisonMin_abs_le_L1 {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (observer owner : Fin n) :
    |comparisonMin hn hmn (v observer) A owner| ≤ valueL1Bound v := by
  let X := bundle A.1 owner
  let hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 owner
  have hInf : |X.inf' hX (v observer)| ≤ valueL1Bound v :=
    inf_abs_le (v observer) X hX (valueL1Bound v)
      (fun g _ => abs_item_le_L1 v observer g)
  have hV := valueL1Bound_nonneg v
  change |if m % n ≠ 0 ∧ X.card = m / n then min (X.inf' hX (v observer)) 0
    else X.inf' hX (v observer)| ≤ valueL1Bound v
  split_ifs with hshort
  · by_cases hle : X.inf' hX (v observer) ≤ 0
    · rw [min_eq_left hle]
      exact hInf
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hle))]
      simpa using hV
  · exact hInf

/-- The private-zero maximum stays in the item-value range. -/
theorem comparisonMax_abs_le_L1 {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (observer owner : Fin n) :
    |comparisonMax hn hmn (v observer) A owner| ≤ valueL1Bound v := by
  let X := bundle A.1 owner
  let hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 owner
  have hSup : |X.sup' hX (v observer)| ≤ valueL1Bound v :=
    sup_abs_le (v observer) X hX (valueL1Bound v)
      (fun g _ => abs_item_le_L1 v observer g)
  have hV := valueL1Bound_nonneg v
  change |if m % n ≠ 0 ∧ X.card = m / n then max (X.sup' hX (v observer)) 0
    else X.sup' hX (v observer)| ≤ valueL1Bound v
  split_ifs with hshort
  · by_cases hle : 0 ≤ X.sup' hX (v observer)
    · rw [max_eq_left hle]
      exact hSup
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hle))]
      simpa using hV
  · exact hSup

/-- The capped residual is bounded by four times the L1 value bound. -/
theorem fairnessResidual_abs_le_L1 {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    |fairnessResidual hn hmn v A i j| ≤ 4 * valueL1Bound v := by
  let V := valueL1Bound v
  have hown := abs_additiveValue_le_L1 v i (bundle A.1 i)
  have hother := abs_additiveValue_le_L1 v i (bundle A.1 j)
  have hmin := comparisonMin_abs_le_L1 hn hmn v A i i
  have hmax := comparisonMax_abs_le_L1 hn hmn v A i j
  have hV : 0 ≤ V := valueL1Bound_nonneg v
  have henv : |rawEnvy v A.1 i j| ≤ 2 * V := by
    unfold rawEnvy
    rcases abs_le.mp hown with ⟨hoLo, hoHi⟩
    rcases abs_le.mp hother with ⟨htLo, htHi⟩
    apply abs_le.mpr
    constructor <;> dsimp [V] at * <;> linarith
  have hsecond : |rawEnvy v A.1 i j +
      comparisonMin hn hmn (v i) A i -
      comparisonMax hn hmn (v i) A j| ≤ 4 * V := by
    rcases abs_le.mp henv with ⟨heLo, heHi⟩
    rcases abs_le.mp hmin with ⟨hmLo, hmHi⟩
    rcases abs_le.mp hmax with ⟨hxLo, hxHi⟩
    apply abs_le.mpr
    constructor <;> dsimp [V] at * <;> linarith
  unfold fairnessResidual
  apply abs_le.mpr
  constructor
  · exact le_min (by linarith [(abs_le.mp henv).1])
      (abs_le.mp hsecond).1
  · have hle := min_le_left
      (rawEnvy v A.1 i j)
      (rawEnvy v A.1 i j +
        comparisonMin hn hmn (v i) A i -
        comparisonMax hn hmn (v i) A j)
    linarith [(abs_le.mp henv).2]

end FairDivision.Optimization
