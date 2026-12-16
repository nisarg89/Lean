import SantaClaus.Algorithm.RootBalance
import Algorithms.SC.RationalBalance

/-! The root LP equations realize the prescribed network demands. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s}

theorem root_conservation (h : Feasible T) (v : RootVertex s) :
    (rootNetwork s).netRat (rootRat (T [])) v = (rootDemand s v : ℚ) := by
  let x := rootRat (T [])
  have f := h.localFlow [] (Nat.zero_le _)
  have ha (i : Agent s) : (rootNetwork s).netRat x (rootAgent s i) = 0 := by
    rw [root_balance_agent]
    change ((T []).empty i + ∑ g, (T []).first i g) -
      (∑ g, ((T []).first i g + (T []).more i g)) +
      ((T []).arrival i - (T []).stop i) = 0
    rw [Finset.sum_add_distrib]
    linarith only [f.balance i]
  have hg (g : Good s) : (rootNetwork s).netRat x (rootGood s g) = 0 := by
    rw [root_balance_good]
    exact sub_self ((T []).load g)
  have ht : (rootNetwork s).netRat x (some none) = (((s.R.card + 1) / 2 : ℕ) : ℚ) := by
    rw [root_balance_sink]
    exact (f.source rfl).2.2
  rcases v with _ | (_ | (i | g))
  · have hs := (rootNetwork s).netRat_sum x
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type, ht] at hs
    unfold rootAgent at ha
    unfold rootGood at hg
    simp only [ha, hg, Finset.sum_const_zero, add_zero] at hs
    rw [rootDemand, Int.cast_neg, Int.cast_natCast]
    exact eq_neg_of_add_eq_zero_left hs
  · rw [rootDemand, Int.cast_natCast]
    exact ht
  · rw [rootDemand, Int.cast_zero]
    exact ha i
  · rw [rootDemand, Int.cast_zero]
    exact hg g

theorem root_feasible (h : Feasible T) :
    (rootNetwork s).feasible (arcDen (rootRat (T []))) (rootDemand s)
      (arcNum (rootRat (T []))) := by
  exact (rootNetwork s).clear_denominators _ _ (root_cap h) (root_conservation h)

theorem root_terminal_prob (h : Feasible T) (i : Agent s) :
    (arcNum (rootRat (T [])) (rootExit s i) : ℝ) / arcDen (rootRat (T [])) =
      (transition T [] i : ℝ) := by
  have hd : (0 : ℝ) < arcDen (rootRat (T [])) := by exact_mod_cast arcDen_pos (rootRat (T []))
  have he := congrArg (fun t : ℚ => (t : ℝ)) (arcNum_eq (rootRat (T [])) (rootExit s i))
  push_cast at he
  rw [he, mul_comm, mul_div_cancel_right₀ _ hd.ne']
  simp only [transition, h.root, div_one]
  rfl

end SantaClaus
