import SantaClaus.Algorithm.RecursiveBudget
import SantaClaus.Algorithm.EstimatorBudget

/-! Total failure and free-good charge bounds for the initial distribution. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {A : Parts s}

theorem root_value_small (h : Feasible T) (a : ExchangeTree.Partition T A) :
    ∑ i, valueTree T A (meanSchedule T) [i] (s.h-1) * (transition T [] i : ℝ) < 1/8 := by
  let E := Real.exp (-(lossSC s.I.n s.h : ℝ) / 320)
  have he : 0 < E := Real.exp_pos _
  have hn : 0 < s.I.n := lt_of_lt_of_le (by decide) s.hn
  have hh := s.depth.1
  have hb := root_budget h (2*E) (by positivity)
    (fun i => valueTree T A (meanSchedule T) [i] (s.h-1)) (fun i =>
      subtree_budget h (2*E) (by positivity) (localValue T A (meanSchedule T))
        (valueTree T A (meanSchedule T)) (localValue_bound h a)
        (fun u => by rw [valueTree]) (fun u k => by rw [valueTree])
        [i] (s.h-1) (by simp only [List.length_cons, List.length_nil]; omega) (by simp))
  refine lt_of_le_of_lt hb (lt_of_le_of_lt ?_ (estimator_value_budget hn s.h))
  change _ ≤ 4 * (s.I.n : ℝ) * E
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.I.n) he.le]

theorem root_charge_small (h : Feasible T) (a : ExchangeTree.Partition T A) :
    ∑ g, ∑ i, (transition T [] i : ℝ) * costTree T A g [i] (s.h-1) ≤ s.I.n := by
  let F (u : History s) (k : ℕ) := ∑ g, costTree T A g u k
  let L (u : History s) := ∑ g, (charge T A u g : ℝ) / 4
  have hl (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) :
      L u ≤ (ownMass T u : ℝ) * 1 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr (charge_total h a u hu hne)
    push_cast at hc
    have hp : (0 : ℝ) ≤ ∑ g, (charge T A u g : ℝ) :=
      Finset.sum_nonneg fun g _ => by exact_mod_cast (charge_bounds h a u hu hne g).1
    unfold L
    rw [← Finset.sum_div]
    linarith
  have hs (u : History s) (k : ℕ) :
      F u (k+1) = L u + ∑ i, meanSchedule T u i * F (i :: u) k := by
    simp only [F, L, costTree, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Good s)) (t := Finset.univ (α := Agent s))]
  have hh := s.depth.1
  have hb := root_budget h 1 zero_le_one (fun i => F [i] (s.h-1)) (fun i =>
    subtree_budget h 1 zero_le_one L F hl (fun u => by simp [F,L,costTree]) hs [i] _
      (by simp only [List.length_cons,List.length_nil]; omega) (by simp))
  rw [Finset.sum_comm]
  simp only [F, Finset.sum_mul, mul_one] at hb
  simpa only [mul_comm] using hb

end SantaClaus
