import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-!
# Telescoping shifted prefix increments

Pairwise interlacing of successive prefix increments implies a bound
on the entire prefix after its first entry.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem shifted_prefix_sum_le
    (f g : ℕ → ℝ) (N : ℕ)
    (h : ∀ k < N,
      f (k + 2) - f (k + 1) ≤ g (k + 1) - g k) :
    f (N + 1) - f 1 ≤ g N - g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hprev : ∀ k < N,
          f (k + 2) - f (k + 1) ≤ g (k + 1) - g k := by
        intro k hk
        exact h k (Nat.lt_succ_of_lt hk)
      have hIH := ih hprev
      have hN := h N (Nat.lt_succ_self N)
      change f (N + 2) - f 1 ≤ g (N + 1) - g 0
      linarith

end FairDivision.Optimization
