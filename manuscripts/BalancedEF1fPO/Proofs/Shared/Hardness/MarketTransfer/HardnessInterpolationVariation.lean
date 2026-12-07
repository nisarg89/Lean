import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSpendingComparison

/-!
# Positive variation along an interpolation stage

The manuscript compares spending along agents whose values change in `T`
small steps. A direct bound by one step size per edge would lose a constant.
The following finite telescoping argument bounds total positive changes by
one plus the accumulated permitted negative changes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- If a sequence starts nonnegative, ends at most one, and each downward
step is at most `K`, then its total upward variation is at most `1+T*K`.
This is the algebraic estimate used in each interpolation stage. -/
theorem interpolation_positive_variation_le
    (q : ℕ → ℝ) (T : ℕ) (K : ℝ)
    (hK : 0 ≤ K) (hq0 : 0 ≤ q 0) (hqT : q T ≤ 1)
    (hstep : ∀ t < T, -K ≤ q (t + 1) - q t) :
    (∑ t ∈ Finset.range T, max (q (t + 1) - q t) 0) ≤
      1 + (T : ℝ) * K := by
  have hneg :
      (∑ t ∈ Finset.range T, max (-(q (t + 1) - q t)) 0) ≤
        (T : ℝ) * K := by
    calc
      _ ≤ ∑ _t ∈ Finset.range T, K := by
        apply Finset.sum_le_sum
        intro t ht
        exact max_le (by linarith [hstep t (Finset.mem_range.mp ht)]) hK
      _ = (T : ℝ) * K := by simp
  have htel : ∀ n : ℕ,
      (∑ t ∈ Finset.range n, (q (t + 1) - q t)) = q n - q 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hsplit :
      (∑ t ∈ Finset.range T, max (q (t + 1) - q t) 0) =
      (∑ t ∈ Finset.range T, (q (t + 1) - q t)) +
      (∑ t ∈ Finset.range T, max (-(q (t + 1) - q t)) 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have h := max_zero_sub_max_neg_zero_eq_self (q (t + 1) - q t)
    linarith
  rw [hsplit, htel]
  linarith

end FairDivision.FE.Hardness
