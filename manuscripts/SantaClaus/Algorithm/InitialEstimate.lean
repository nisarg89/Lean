import SantaClaus.Algorithm.ConditionalLoad
import SantaClaus.Algorithm.RootBudget
import SantaClaus.Algorithm.RootFlow

/-! An explicit estimator in the terminal masses and all deeper coin parameters.
A matched owner and the corresponding good have identical load. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

def monitored (s : ExchangeInput) : Finset (Good s) :=
  Finset.univ.filter fun g => s.M g ≠ none

theorem monitored_card (s : ExchangeInput) : (monitored s).card ≤ s.I.n := by
  let i₀ : Agent s := ⟨0, lt_of_lt_of_le (by decide) s.hn⟩
  let f (g : Good s) := (s.M g).getD i₀
  have hm (g : Good s) (hg : g ∈ monitored s) : s.M g = some (f g) := by
    have hn := (Finset.mem_filter.mp hg).2
    unfold f
    cases he : s.M g with
    | none => exact (hn he).elim
    | some i => rfl
  suffices (monitored s).card ≤ (Finset.univ (α := Agent s)).card by
    simpa only [Agent, Finset.card_univ, Fintype.card_fin] using this
  apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
  intro g hg v hv he
  exact s.single (f v) g v ((hm g hg).trans (congrArg some he)) (hm v hv)

variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)

def firstValue (p : CoinPlan s) (i : Agent s) : ℝ :=
  valueTree T A p [i] (s.h-1)

def firstMoment (p : CoinPlan s) (g : Good s) (i : Agent s) : DualNumber ℝ :=
  loadTree T A p g [i] (s.h-1)

def selectionMark (x : Agent s → ℝ) (p : CoinPlan s) : ℝ :=
  initialMark s.I.n s.h Finset.univ (monitored s) Finset.univ (firstValue T A p)
    (firstMoment T A p) (firstMoment T A p) x

variable {T A}

theorem selectionMark_small (h : Feasible T) (a : ExchangeTree.Partition T A) :
    selectionMark T A (fun i => transition T [] i) (meanSchedule T) < 1 := by
  let F (g : Good s) := ∏ i : Agent s, keepMoment (transition T [] i : ℝ)
    (firstMoment T A (meanSchedule T) g i)
  let W (g : Good s) := ∑ i, (transition T [] i : ℝ) * costTree T A g [i] (s.h-1)
  have hn : 0 < s.I.n := lt_of_lt_of_le (by decide) s.hn
  have hp (g : Good s) : MomentBound (s.h+1) (W g) (F g) ∧ (F g).fst ≤ 2 :=
    rootLoad_bound h a g
  have hc : (monitored s).card ≤ 2^(roundsLog s.I.n) :=
    (monitored_card s).trans ((show s.I.n ≤ 2*s.I.n by omega).trans
      (roundsLog_bounds hn).2.2.2.2)
  have hb : (∑ g ∈ monitored s, (F g).fst) ≤ (2 : ℝ)^(roundsLog s.I.n + 1) := by
    refine (Finset.sum_le_sum (fun g _ => (hp g).2)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
  have hw : (∑ g, (F g).snd) ≤ 2^(s.h+1) * (s.I.n : ℝ) := by
    refine (Finset.sum_le_sum (fun g _ => (hp g).1.2.2.2)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (root_charge_small h a) (by positivity)
  have hh : 32 * (∑ g, (F g).snd) ≤ 128 * (s.I.n : ℝ) * 2^(s.h+1) := by
    have ht : 0 ≤ (2 : ℝ)^(s.h+1) * (s.I.n : ℝ) := by positivity
    linarith only [ht, hw]
  exact lt_of_le_of_lt
    (add_le_add (root_value_small h a).le (div_le_div_of_nonneg_right
      (add_le_add hb hh) (by positivity))) (estimator_load_budget hn s.h)

end SantaClaus
