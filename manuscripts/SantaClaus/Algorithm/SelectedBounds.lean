import SantaClaus.Algorithm.NodeLiveness

/-! Bounds on deterministic, selected contributions. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {A : Parts s}
    {p : CoinPlan s} {x : Agent s → ℝ} {v : History s}

theorem node_value_bound (h : Feasible T) (a : ExchangeTree.Partition T A) (hb : BinarySchedule p)
    (hv : NodeLive T x v) (e : Agent s ⊕ Good s) :
    0 ≤ coinValue T A p v e ∧ lossSC s.I.n s.h * coinValue T A p v e ≤ 1 := by
  cases e with
  | inl i =>
    have hc := child_value_bounds h a v hv.2.1 hv.1 i
    unfold loss at hc
    rcases hb v hv.2.1 i with he|he
    · simp [coinValue,he]
    · simp only [coinValue,he,one_mul]
      exact_mod_cast hc
  | inr g =>
    have hc := z_bounds h a v hv.2.1 hv.1 (.inr g)
    rw [z] at hc
    unfold loss at hc
    rw [coinValue]
    exact_mod_cast hc

theorem node_load_bound (h : Feasible T) (a : ExchangeTree.Partition T A)
    (hv : NodeLive T x v) (g : Good s) :
    0 ≤ (d T A v g : ℝ) ∧ (d T A v g : ℝ) ≤ 2 := by
  exact_mod_cast d_bounds h a v hv.2.1 hv.1 g

theorem node_charge_bound (h : Feasible T) (a : ExchangeTree.Partition T A)
    (hv : NodeLive T x v) (g : Good s) :
    0 ≤ (charge T A v g : ℝ)/4 := by
  exact div_nonneg (by exact_mod_cast (charge_bounds h a v hv.2.1 hv.1 g).1) (by norm_num)

end SantaClaus
