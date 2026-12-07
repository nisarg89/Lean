import FairDivision.Computation.Optimization.Convexity.QuadraticStrict
import FairDivision.Computation.Optimization.Duality.DualBoxConvex

/-!
# Convexity of the balanced dual objective

The positive-part row term is convex. Together with the strictly convex
quadratic penalty, this will make the regularized boxed dual optimum unique.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem max_midpoint_le (a b : ℝ) :
    max ((a + b) / 2) 0 ≤ (max a 0 + max b 0) / 2 := by
  apply max_le
  · have ha := le_max_left a 0
    have hb := le_max_left b 0
    linarith
  · have ha := le_max_right a 0
    have hb := le_max_right b 0
    linarith

/-- Midpoint convexity of the unregularized balanced dual objective. -/
theorem balancedDualObjective_midpoint_le {n m : ℕ}
    (x y : DualPoint n m) :
    balancedDualObjective (dualMidpoint x y).1 (dualMidpoint x y).2 ≤
      (balancedDualObjective x.1 x.2 +
        balancedDualObjective y.1 y.2) / 2 := by
  let r : ℝ := ((m / n : ℕ) : ℝ)
  have hrow (i : Fin n) :
      r * ((x.1 i + y.1 i) / 2) + max ((x.1 i + y.1 i) / 2) 0 ≤
        (r * x.1 i + max (x.1 i) 0 +
          (r * y.1 i + max (y.1 i) 0)) / 2 := by
    dsimp [r]
    linarith [max_midpoint_le (x.1 i) (y.1 i)]
  have hrows :
      (∑ i : Fin n, (r * ((x.1 i + y.1 i) / 2) +
        max ((x.1 i + y.1 i) / 2) 0)) ≤
      ((∑ i : Fin n, (r * x.1 i + max (x.1 i) 0)) +
        (∑ i : Fin n, (r * y.1 i + max (y.1 i) 0))) / 2 := by
    calc
      _ ≤ ∑ i : Fin n,
          (r * x.1 i + max (x.1 i) 0 +
            (r * y.1 i + max (y.1 i) 0)) / 2 :=
          Finset.sum_le_sum (fun i _ => hrow i)
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hprices :
      (∑ g : Fin m, (x.2 g + y.2 g) / 2) =
      ((∑ g : Fin m, x.2 g) + (∑ g : Fin m, y.2 g)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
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
  unfold balancedDualObjective
  simp only [hmidξ, hmidp]
  change
    (∑ g : Fin m, (x.2 g + y.2 g) / 2) +
      (∑ i : Fin n, (r * ((x.1 i + y.1 i) / 2) +
        max ((x.1 i + y.1 i) / 2) 0)) ≤
    (((∑ g : Fin m, x.2 g) +
        (∑ i : Fin n, (r * x.1 i + max (x.1 i) 0))) +
      ((∑ g : Fin m, y.2 g) +
        (∑ i : Fin n, (r * y.1 i + max (y.1 i) 0)))) / 2
  linarith

/-- Positive quadratic regularization is strictly midpoint convex. -/
theorem regularizedDualObjective_midpoint_lt {n m : ℕ}
    (lam : ℝ) (hlam : 0 < lam)
    (x y : DualPoint n m) (hxy : x ≠ y) :
    regularizedDualObjective lam (dualMidpoint x y) <
      (regularizedDualObjective lam x + regularizedDualObjective lam y) / 2 := by
  have hobj := balancedDualObjective_midpoint_le x y
  have hpen := dualQuadraticPenalty_midpoint_lt x y hxy
  unfold regularizedDualObjective
  have hmul := mul_lt_mul_of_pos_left hpen hlam
  linarith

end FairDivision.Optimization
