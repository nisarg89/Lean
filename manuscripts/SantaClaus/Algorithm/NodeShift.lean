import SantaClaus.Algorithm.NodeLiveness

/-! Reindex each non-initial selected occurrence by its parent and child label. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s}
    {p : CoinPlan s} {x : Agent s → ℝ}

def nextTotal (p : CoinPlan s) (f : History s → ℚ) (u : History s) : ℚ :=
  ∑ i, if p u i = 1 then f (i :: u) else 0

theorem subtree_shift (h : Feasible T) (hs : SupportedSchedule T p)
    (f : History s → ℚ) (u : History s) (k : ℕ) (hk : u.length + k = s.h) :
    ((subtreeNodes p u k).map f).sum =
      f u + ((subtreeNodes p u k).map (nextTotal p f)).sum := by
  induction k generalizing u with
  | zero =>
    have ht := hs.bottom h u (by omega)
    simp [subtreeNodes,nextTotal,ht]
  | succ k ih =>
    rw [subtreeNodes,List.map_cons,List.sum_cons,branches_sum,
      List.map_cons,List.sum_cons,branches_sum]
    refine congrArg₂ (· + ·) rfl ?_
    rw [nextTotal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : p u i = 1
    · simp only [enabled,he,ite_true]
      exact ih _ (by simp only [List.length_cons]; omega)
    · simp [enabled,he]

theorem forest_shift (h : Feasible T) (hs : SupportedSchedule T p)
    (f : History s → ℚ) (hn : ∀ i, f [i] = 0) :
    ((forestNodes x p).map f).sum = ((forestNodes x p).map (nextTotal p f)).sum := by
  rw [forestNodes,branches_sum,branches_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x i = 1
  · have hh := s.depth.1
    have he := subtree_shift h hs f [i] (s.h-1)
      (by simp only [List.length_cons,List.length_nil]; omega)
    simpa only [enabled,hi,ite_true,hn,zero_add] using he
  · simp [enabled,hi]

end SantaClaus
