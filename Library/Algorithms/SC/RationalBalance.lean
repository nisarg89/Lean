import Algorithms.SC.RationalNetwork

/-! Rational and scaled integer incidence equations. -/
noncomputable section
namespace SantaClaus
variable {V E : Type*} [Fintype E] [DecidableEq V] (N : UnitNetwork V E)

theorem UnitNetwork.netRat_sum [Fintype V] (x : E → ℚ) :
    ∑ v, N.netRat x v = 0 := by
  unfold netRat
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.mul_sum]
  simp [arrival, Finset.sum_sub_distrib]

theorem UnitNetwork.netRat_of_scaled {b : V → ℤ} {y : E → ℤ} {D : ℤ}
    (hy : N.feasible D b y) (v : V) :
    N.netRat (fun e => (y e : ℚ) / D) v = b v := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hy.1
  have he := congrArg (fun t : ℤ => (t : ℚ)) (hy.2.2 v)
  simp only [net, Int.cast_sum, Int.cast_mul] at he
  unfold netRat
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [he, mul_comm, mul_div_cancel_right₀ _ hd.ne']

end SantaClaus
