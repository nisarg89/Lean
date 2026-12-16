import SantaClaus.Algorithm.ExpectedTree

/-! The normalized nonroot masses bound any additive nonnegative local budget. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {A : Parts s}

theorem subtree_budget (h : Feasible T) (C : ℝ) (hC : 0 ≤ C)
    (L : History s → ℝ) (F : History s → ℕ → ℝ)
    (hl : ∀ u : History s, u.length ≤ s.h → u ≠ [] → L u ≤ (ownMass T u : ℝ) * C)
    (h₀ : ∀ u, F u 0 = L u)
    (hs : ∀ u k, F u (k+1) = L u + ∑ i, meanSchedule T u i * F (i :: u) k)
    (u : History s) (k : ℕ) (hk : u.length + k = s.h) (hne : u ≠ []) :
    F u k ≤ (budgetMass T u : ℝ) * C := by
  induction k generalizing u with
  | zero =>
    have hu : u.length = s.h := by omega
    have ht (i : Agent s) : transition T u i = 0 := by
      simp [transition, (h.localFlow u hu.le).bottom hu i]
    rw [h₀, h.mass_rec u hu.le]
    simpa only [ht, zero_mul, Finset.sum_const_zero, add_zero] using hl u hu.le hne
  | succ k ih =>
    have hu : u.length ≤ s.h := by omega
    rw [hs, h.mass_rec u hu]
    push_cast
    rw [add_mul, Finset.sum_mul]
    refine add_le_add (hl u hu hne) (Finset.sum_le_sum fun i _ => ?_)
    have hi : (i :: u).length + k = s.h := by simp only [List.length_cons]; omega
    have ht : 0 ≤ (transition T u i : ℝ) := by exact_mod_cast (h.transition_bounds u hu i).1
    have hm : 0 ≤ (budgetMass T (i :: u) : ℝ) := by
      exact_mod_cast (h.budget_mass (i :: u) (by omega)).1
    rw [mul_assoc]
    unfold meanSchedule
    exact (mul_le_mul_of_nonneg_left (ih _ hi (List.cons_ne_nil _ _))
      (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hm hC))

theorem root_budget (h : Feasible T) (C : ℝ) (hC : 0 ≤ C)
    (F : Agent s → ℝ) (hf : ∀ i, F i ≤ (budgetMass T [i] : ℝ) * C) :
    ∑ i, F i * (transition T [] i : ℝ) ≤ s.I.n * C := by
  have hu : ([] : History s).length ≤ s.h := Nat.zero_le _
  have hb : (budgetMass T [] : ℝ) ≤ s.I.n := by exact_mod_cast (h.budget_mass [] hu).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hC)
  rw [h.mass_rec [] hu]
  simp only [ownMass, ite_true, zero_add]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have ht : 0 ≤ (transition T [] i : ℝ) := by
    exact_mod_cast (h.transition_bounds [] hu i).1
  exact (mul_le_mul_of_nonneg_right (hf i) ht).trans (by apply le_of_eq; ring)

end SantaClaus
