import BalancedEF1fPO.Proofs.Shared.Verification.Padding.PaddingProjection

/-!
# Fractional Pareto efficiency under zero-valued padding

The unconstrained fractional comparison allows any complete nonnegative
fractional allocation of the original items. A padded comparison is obtained
by filling row deficits with fractions of the universally zero-valued dummies.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A complete nonnegative fractional allocation without row-size bounds. -/
def IsUnconstrainedFractional {n m : ℕ}
    (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧
  (∀ g, (∑ i : Fin n, x i g) = 1)

/-- Fractional Pareto optimality against every complete fractional allocation,
with no balance restriction. -/
def IsUnconstrainedFPO {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (A : Allocation n m) : Prop :=
  ∀ x : Fin n → Fin m → ℝ, IsUnconstrainedFractional x →
    ¬ ((∀ i : Fin n,
        additiveValue v i (bundle A i) ≤ fractionalValue v x i) ∧
      ∃ i : Fin n,
        additiveValue v i (bundle A i) < fractionalValue v x i)

/-- The padded bundle's additive value equals the projected original bundle's
value because the dummies are zero-valued. -/
theorem paddedIntegralValue_eq_original {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (A : Allocation n (m + dummyCount n m)) (i : Fin n) :
    additiveValue (paddedValue v) i (bundle A i) =
      additiveValue v i (bundle (projectPaddedAllocation A) i) := by
  change (∑ g ∈ bundle A i, paddedValue v i g) =
    ∑ g ∈ bundle (projectPaddedAllocation A) i, v i g
  rw [paddedValue_projectPaddedSet, projectPaddedSet_bundle]

/-- The dummy fractions contribute zero to every agent's utility. -/
theorem paddedFractionalValue_eq_original {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (y : Fin n → Fin (dummyCount n m) → ℝ) (i : Fin n) :
    fractionalValue (paddedValue v)
      (fun j => Fin.append (x j) (y j)) i = fractionalValue v x i := by
  unfold fractionalValue
  rw [Fin.sum_univ_add]
  simp [paddedValue]

private theorem paddedSize_div {n m : ℕ} (hn : 0 < n) :
    (m + dummyCount n m) / n = m := by
  have hsize : m + dummyCount n m = m * n := by
    unfold dummyCount
    have h : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn)
    calc
      m + m * (n - 1) = m * ((n - 1) + 1) := by ring
      _ = m * n := by rw [h]
  rw [hsize, mul_comm m n]
  exact Nat.mul_div_cancel_left m hn

/-- Any unconstrained fractional allocation extends to a balanced fractional
allocation after adding the prescribed zero-valued dummies. -/
theorem isBalancedFractional_padded {n m : ℕ}
    (hn : 1 < n) (hm : 0 < m)
    (x : Fin n → Fin m → ℝ) (hx : IsUnconstrainedFractional x) :
    ∃ y : Fin n → Fin (dummyCount n m) → ℝ,
      IsBalancedFractional (fun i => Fin.append (x i) (y i)) := by
  unfold dummyCount
  obtain ⟨y, hy0, hycol, hyrow⟩ :=
    completeFractionalWithDummies hn hm x hx.1 hx.2
  refine ⟨y, ?_⟩
  have hrow (i : Fin n) :
      (∑ g : Fin (m + m * (n - 1)), Fin.append (x i) (y i) g) = m := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hyrow i]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i g
    induction g using Fin.addCases with
    | left g => simpa using hx.1 i g
    | right g => simpa using hy0 i g
  · intro g
    induction g using Fin.addCases with
    | left g => simpa using hx.2 g
    | right g => simpa using hycol g
  · intro i
    have hq : (m + m * (n - 1)) / n = m := by
      simpa only [dummyCount] using
        (paddedSize_div (m := m) (lt_trans Nat.zero_lt_one hn))
    dsimp only
    rw [hrow i, hq]
    constructor <;> norm_num

/-- Constrained fractional efficiency of a padded allocation implies
unconstrained fractional efficiency after deleting its zero-valued dummies. -/
theorem constrainedFPO_projectPaddedAllocation {n m : ℕ}
    (hn : 1 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℝ)
    (A : Allocation n (m + dummyCount n m))
    (hfpo : IsConstrainedFPO (paddedValue v) A) :
    IsUnconstrainedFPO v (projectPaddedAllocation A) := by
  intro x hx hbetter
  obtain ⟨y, hy⟩ := isBalancedFractional_padded hn hm x hx
  let z : Fin n → Fin (m + dummyCount n m) → ℝ :=
    fun i => Fin.append (x i) (y i)
  have hutil (i : Fin n) :
      fractionalValue (paddedValue v) z i = fractionalValue v x i :=
    paddedFractionalValue_eq_original v x y i
  have hint (i : Fin n) :
      additiveValue (paddedValue v) i (bundle A i) =
        additiveValue v i (bundle (projectPaddedAllocation A) i) :=
    paddedIntegralValue_eq_original v A i
  apply hfpo z hy
  constructor
  · intro i
    rw [hint i, hutil i]
    exact hbetter.1 i
  · obtain ⟨i, hi⟩ := hbetter.2
    refine ⟨i, ?_⟩
    rw [hint i, hutil i]
    exact hi

end FairDivision.FE
