import FairDivision.Computation.Optimization.Prices.RegularizedDual

/-!
# Strict midpoint inequality for the dual quadratic penalty

The sum of coordinate squares has a strict midpoint inequality whenever
two dual points differ. This supplies uniqueness of the regularized dual
minimizer once convexity of the unregularized objective is established.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A finite sum-of-squares identity for the midpoint of two vectors. -/
theorem sum_sq_midpoint_identity {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) :
    (∑ i : ι, ((f i + g i) / 2) ^ 2) +
      (1 / 4 : ℝ) * (∑ i : ι, (f i - g i) ^ 2) =
        ((∑ i : ι, (f i) ^ 2) +
          (∑ i : ι, (g i) ^ 2)) / 2 := by
  calc
    _ = ∑ i : ι,
        (((f i + g i) / 2) ^ 2 +
          (1 / 4 : ℝ) * (f i - g i) ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ i : ι, ((f i) ^ 2 + (g i) ^ 2) / 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ((∑ i : ι, (f i) ^ 2) +
          (∑ i : ι, (g i) ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- The quadratic penalty vanishes only at the zero dual point. -/
theorem dualQuadraticPenalty_eq_zero_iff {n m : ℕ}
    (z : DualPoint n m) : dualQuadraticPenalty z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hξnon : 0 ≤ ∑ i : Fin n, (z.1 i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hpnon : 0 ≤ ∑ g : Fin m, (z.2 g) ^ 2 :=
      Finset.sum_nonneg (fun g _ => sq_nonneg _)
    have hξzero : (∑ i : Fin n, (z.1 i) ^ 2) = 0 := by
      unfold dualQuadraticPenalty at hz
      linarith
    have hpzero : (∑ g : Fin m, (z.2 g) ^ 2) = 0 := by
      unfold dualQuadraticPenalty at hz
      linarith
    apply Prod.ext
    · funext i
      have h := (Finset.sum_sq_eq_zero_iff
        (Finset.univ : Finset (Fin n)) z.1).mp (by simpa using hξzero)
      exact h i (Finset.mem_univ i)
    · funext g
      have h := (Finset.sum_sq_eq_zero_iff
        (Finset.univ : Finset (Fin m)) z.2).mp (by simpa using hpzero)
      exact h g (Finset.mem_univ g)
  · intro hz
    subst z
    simp [dualQuadraticPenalty]

/-- The quadratic penalty of a nonzero dual point is positive. -/
theorem dualQuadraticPenalty_pos_of_ne_zero {n m : ℕ}
    (z : DualPoint n m) (hz : z ≠ 0) :
    0 < dualQuadraticPenalty z := by
  have hne : dualQuadraticPenalty z ≠ 0 :=
    fun h => hz ((dualQuadraticPenalty_eq_zero_iff z).mp h)
  exact lt_of_le_of_ne (dualQuadraticPenalty_nonneg z) hne.symm

/-- Midpoint of two dual points. -/
noncomputable def dualMidpoint {n m : ℕ} (x y : DualPoint n m) : DualPoint n m :=
  (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y

/-- The penalty at the midpoint is strictly below the average when the
two dual points differ. -/
theorem dualQuadraticPenalty_midpoint_lt {n m : ℕ}
    (x y : DualPoint n m) (hxy : x ≠ y) :
    dualQuadraticPenalty (dualMidpoint x y) <
      (dualQuadraticPenalty x + dualQuadraticPenalty y) / 2 := by
  have hξ := sum_sq_midpoint_identity x.1 y.1
  have hp := sum_sq_midpoint_identity x.2 y.2
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos := dualQuadraticPenalty_pos_of_ne_zero (x - y) hdiff
  have hmidξ (i : Fin n) :
      (dualMidpoint x y).1 i = (x.1 i + y.1 i) / 2 := by
    simp only [dualMidpoint, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmidp (g : Fin m) :
      (dualMidpoint x y).2 g = (x.2 g + y.2 g) / 2 := by
    simp only [dualMidpoint, Prod.snd_add, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiffξ (i : Fin n) : (x - y).1 i = x.1 i - y.1 i := by
    rfl
  have hdiffp (g : Fin m) : (x - y).2 g = x.2 g - y.2 g := by
    rfl
  have hid : dualQuadraticPenalty (dualMidpoint x y) +
      (1 / 4 : ℝ) * dualQuadraticPenalty (x - y) =
      (dualQuadraticPenalty x + dualQuadraticPenalty y) / 2 := by
    simp only [dualQuadraticPenalty, hmidξ, hmidp, hdiffξ, hdiffp]
    have hsum := congrArg₂ (· + ·) hξ hp
    convert hsum using 1 <;> ring
  have hquarter : 0 < (1 / 4 : ℝ) * dualQuadraticPenalty (x - y) :=
    mul_pos (by norm_num) hpos
  exact (lt_add_of_pos_right _ hquarter).trans_eq hid

end FairDivision.Optimization
