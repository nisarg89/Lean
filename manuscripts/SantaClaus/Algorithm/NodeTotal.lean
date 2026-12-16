import SantaClaus.Algorithm.SupportedSchedule
import SantaClaus.Algorithm.InitialEstimate

/-! Evaluate the deterministic estimator on the selected occurrence list. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)
    {p : CoinPlan s} {x : Agent s → ℝ}

def localMoment (g : Good s) (u : History s) : DualNumber ℝ :=
  nodeMoment (d T A u g : ℝ) ((charge T A u g : ℝ) / 4)

theorem keep_zero (a : DualNumber ℝ) : keepMoment 0 a = 1 := by
  simp only [keepMoment, zero_mul, add_zero]
  rfl

theorem keep_one (a : DualNumber ℝ) : keepMoment 1 a = a := by
  simp only [keepMoment, one_mul, show 1 + (a.fst - 1) = a.fst by ring]
  rfl

theorem nodes_value (hb : BinarySchedule p)
    (u : History s) (k : ℕ) (hk : u.length + k = s.h) :
    ((subtreeNodes p u k).map (localValue T A p)).sum = valueTree T A p u k := by
  induction k generalizing u with
  | zero => simp [subtreeNodes,valueTree]
  | succ k ih =>
    rw [subtreeNodes,List.map_cons,List.sum_cons,branches_sum,valueTree]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    have hj := ih (j :: u) (by simp only [List.length_cons]; omega)
    rcases hb u (by omega) j with he|he <;> simp [enabled,he,hj]

theorem nodes_load (hb : BinarySchedule p) (g : Good s)
    (u : History s) (k : ℕ) (hk : u.length + k = s.h) :
    ((subtreeNodes p u k).map (localMoment T A g)).prod = loadTree T A p g u k := by
  induction k generalizing u with
  | zero => simp [subtreeNodes,loadTree,localMoment]
  | succ k ih =>
    rw [subtreeNodes,List.map_cons,List.prod_cons,branches_prod,loadTree]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_)
    have hj := ih (j :: u) (by simp only [List.length_cons]; omega)
    rcases hb u (by omega) j with he|he
    · simp [enabled,he,keep_zero]
    · simp [enabled,he,keep_one,hj]

theorem forest_value (hb : BinarySchedule p) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    ((forestNodes x p).map (localValue T A p)).sum = ∑ i, firstValue T A p i * x i := by
  rw [forestNodes,branches_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := s.depth.1
  have he := nodes_value T A hb [i] (s.h-1)
    (by simp only [List.length_cons,List.length_nil]; omega)
  rcases hx i with hi|hi <;> simp [enabled,hi,he,firstValue]

theorem forest_load (hb : BinarySchedule p) (hx : ∀ i, x i = 0 ∨ x i = 1) (g : Good s) :
    ((forestNodes x p).map (localMoment T A g)).prod =
      ∏ i, keepMoment (x i) (firstMoment T A p g i) := by
  rw [forestNodes,branches_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hh := s.depth.1
  have he := nodes_load T A hb g [i] (s.h-1)
    (by simp only [List.length_cons,List.length_nil]; omega)
  rcases hx i with hi|hi
  · simp [enabled,hi,keep_zero]
  · simp [enabled,hi,keep_one,he,firstMoment]

end SantaClaus
