import FairDivision.Computation.Optimization.Flow.ResidualBounds

/-!
# Per-item bounds for the finite FE boundary label

The manuscript bounds each singleton value by `V`, then uses balanced
bundle size `r` or `r+1`. These estimates are sharper than the shared
instance-wide `valueL1Bound`; they are needed to instantiate the paper's
numerical H and K choices in the finite shifted-flow boundary proof.

-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A balanced bundle has at most `floor(m/n)+1` items. -/
theorem balancedBundle_card_le_succ {n m : ℕ}
    (A : BalancedAllocation n m) (i : Fin n) :
    (bundle A.1 i).card ≤ m / n + 1 := by
  rcases A.2 i with h | h
  · omega
  · unfold upperSize at h
    split_ifs at h <;> omega

/-- An additive value on a finite bundle is bounded by its cardinality
and a uniform singleton-value bound. -/
theorem abs_additiveValue_le_card_mul {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (i : Fin n)
    (X : Finset (Fin m)) (V : ℝ)
    (hV : ∀ g, |v i g| ≤ V) :
    |additiveValue v i X| ≤ (X.card : ℝ) * V := by
  unfold additiveValue
  calc
    |∑ g ∈ X, v i g| ≤ ∑ g ∈ X, |v i g| :=
      Finset.abs_sum_le_sum_abs (v i) X
    _ ≤ ∑ _g ∈ X, V := by
      apply Finset.sum_le_sum
      intro g _
      exact hV g
    _ = (X.card : ℝ) * V := by simp

/-- Each balanced bundle has value at most `(r+1)V` in absolute value. -/
theorem abs_balancedBundleValue_le {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n)
    (V : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ k g, |v k g| ≤ V) :
    |additiveValue v i (bundle A.1 j)| ≤ ((m / n : ℕ) : ℝ) * V + V := by
  have hcard := balancedBundle_card_le_succ A j
  have hcardR : ((bundle A.1 j).card : ℝ) ≤ ((m / n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcardR hV
  have hsum := abs_additiveValue_le_card_mul v i (bundle A.1 j) V (hitem i)
  have hcast : (((m / n + 1 : ℕ) : ℝ) * V) =
      ((m / n : ℕ) : ℝ) * V + V := by
    push_cast
    ring
  rw [hcast] at hmul
  exact hsum.trans hmul

/-- The utility difference between two complete balanced bundles is
bounded by the manuscript's `K = 2(r+1)V`. -/
theorem balancedBundleValue_sub_le_K {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j k : Fin n)
    (V : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V) :
    additiveValue v i (bundle A.1 j) -
      additiveValue v i (bundle A.1 k) ≤
      2 * (((m / n : ℕ) : ℝ) + 1) * V := by
  have hj := abs_balancedBundleValue_le v A i j V hV hitem
  have hk := abs_balancedBundleValue_le v A i k V hV hitem
  rcases abs_le.mp hj with ⟨_, hjhi⟩
  rcases abs_le.mp hk with ⟨hklo, _⟩
  nlinarith

/-- The comparison minimum, including the private short-bundle zero,
stays within the singleton-value range. -/
theorem comparisonMin_abs_le_item {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (observer owner : Fin n)
    (V : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V) :
    |comparisonMin hn hmn (v observer) A owner| ≤ V := by
  let X := bundle A.1 owner
  let hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 owner
  have hInf : |X.inf' hX (v observer)| ≤ V := by
    obtain ⟨g, _, heq⟩ := Finset.exists_mem_eq_inf' hX (v observer)
    rw [heq]
    exact hitem observer g
  change |if m % n ≠ 0 ∧ X.card = m / n then
    min (X.inf' hX (v observer)) 0 else X.inf' hX (v observer)| ≤ V
  split_ifs with hshort
  · by_cases hle : X.inf' hX (v observer) ≤ 0
    · rw [min_eq_left hle]
      exact hInf
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hle))]
      simpa using hV
  · exact hInf

/-- The comparison maximum, including the private short-bundle zero,
stays within the singleton-value range. -/
theorem comparisonMax_abs_le_item {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (observer owner : Fin n)
    (V : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V) :
    |comparisonMax hn hmn (v observer) A owner| ≤ V := by
  let X := bundle A.1 owner
  let hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 owner
  have hSup : |X.sup' hX (v observer)| ≤ V := by
    obtain ⟨g, _, heq⟩ := Finset.exists_mem_eq_sup' hX (v observer)
    rw [heq]
    exact hitem observer g
  change |if m % n ≠ 0 ∧ X.card = m / n then
    max (X.sup' hX (v observer)) 0 else X.sup' hX (v observer)| ≤ V
  split_ifs with hshort
  · by_cases hle : 0 ≤ X.sup' hX (v observer)
    · rw [max_eq_left hle]
      exact hSup
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hle))]
      simpa using hV
  · exact hSup

/-- The manuscript's residual bound `H=2(r+2)V`, using balanced bundle
cardinality rather than the instance-wide L1 sum. -/
theorem fairnessResidual_abs_le_H {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n)
    (V : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V) :
    |fairnessResidual hn hmn v A i j| ≤
      2 * (((m / n : ℕ) : ℝ) + 2) * V := by
  have hown := abs_balancedBundleValue_le v A i i V hV hitem
  have hother := abs_balancedBundleValue_le v A i j V hV hitem
  have hmin := comparisonMin_abs_le_item hn hmn v A i i V hV hitem
  have hmax := comparisonMax_abs_le_item hn hmn v A i j V hV hitem
  have hraw : |rawEnvy v A.1 i j| ≤
      2 * (((m / n : ℕ) : ℝ) + 1) * V := by
    unfold rawEnvy
    rcases abs_le.mp hown with ⟨hoLo, hoHi⟩
    rcases abs_le.mp hother with ⟨htLo, htHi⟩
    apply abs_le.mpr
    constructor <;> nlinarith
  have hadjusted : |rawEnvy v A.1 i j +
      comparisonMin hn hmn (v i) A i -
      comparisonMax hn hmn (v i) A j| ≤
      2 * (((m / n : ℕ) : ℝ) + 2) * V := by
    rcases abs_le.mp hraw with ⟨hrLo, hrHi⟩
    rcases abs_le.mp hmin with ⟨hmLo, hmHi⟩
    rcases abs_le.mp hmax with ⟨hxLo, hxHi⟩
    apply abs_le.mpr
    constructor <;> nlinarith
  unfold fairnessResidual
  apply abs_le.mpr
  constructor
  · exact le_min (by nlinarith [(abs_le.mp hraw).1])
      (abs_le.mp hadjusted).1
  · have hle := min_le_left
      (rawEnvy v A.1 i j)
      (rawEnvy v A.1 i j +
        comparisonMin hn hmn (v i) A i -
        comparisonMax hn hmn (v i) A j)
    nlinarith [(abs_le.mp hraw).2]

end FairDivision.FE
