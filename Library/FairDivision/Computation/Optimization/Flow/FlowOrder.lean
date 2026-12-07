import FairDivision.Computation.Optimization.Prices.FairnessFlow

/-!
# An ordered flow with zero divergence vanishes

A positive flow strictly increases a real potential. Thus a finite
nonnegative flow cannot circulate if every vertex has zero divergence.
The weighted-divergence proof avoids choosing a topological ordering.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A finite nonnegative flow with zero divergence and a strict potential
increase along every positive edge is identically zero. -/
theorem flow_eq_zero_of_increasing_potential {n : ℕ}
    (F : Fin n → Fin n → ℝ) (c : Fin n → ℝ)
    (hF : ∀ i j, 0 ≤ F i j)
    (hinc : ∀ i j, 0 < F i j → c i < c j)
    (hdiv : ∀ i, (∑ j : Fin n, F i j) = ∑ j : Fin n, F j i) :
    ∀ i j, F i j = 0 := by
  have hterm : ∀ i j, 0 ≤ (c j - c i) * F i j := by
    intro i j
    by_cases hzero : F i j = 0
    · simp [hzero]
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt
        (hinc i j (lt_of_le_of_ne (hF i j) (Ne.symm hzero))))) (hF i j)
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      (c j - c i) * F i j) = 0 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, (c j - c i) * F i j) =
          (∑ i : Fin n, ∑ j : Fin n, c j * F i j) -
            (∑ i : Fin n, ∑ j : Fin n, c i * F i j) := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]
      _ = (∑ j : Fin n, c j * (∑ i : Fin n, F i j)) -
            (∑ i : Fin n, c i * (∑ j : Fin n, F i j)) := by
              congr 1
              · rw [Finset.sum_comm]
                simp_rw [Finset.mul_sum]
              · simp_rw [Finset.mul_sum]
      _ = 0 := by
            simp_rw [← hdiv]
            ring
  intro i j
  have houter := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => hterm i j))).mp hsum i
    (Finset.mem_univ i)
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hterm i j)).mp houter j (Finset.mem_univ j)
  by_contra hneq
  have hpos : 0 < F i j := lt_of_le_of_ne (hF i j) (Ne.symm hneq)
  have hgap : 0 < c j - c i := sub_pos.mpr (hinc i j hpos)
  have := mul_pos hgap hpos
  linarith

end FairDivision.Optimization
