import SantaClaus.Algorithm.Recovery

/-! Overloaded endpoints cost less than one thirty-second of utility
at every selected occurrence. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (p : CoinPlan s) (K : Finset (Good s)) (u : History s)

def retainedValue : ℚ :=
  (∑ i, if p u i = 1 then childValue T A u i else 0) +
  ∑ g, if g ∈ K then 0 else charge T A u g / 4

theorem value_split (hb : BinarySchedule p) (hu : u.length ≤ s.h) :
    ∑ e, coinValue T A p u e =
      (retainedValue T A p K u : ℝ) + ∑ g ∈ K, (charge T A u g : ℝ) / 4 := by
  have he : ∑ g ∈ K, (charge T A u g : ℝ) / 4 =
      ∑ g, if g ∈ K then (charge T A u g : ℝ) / 4 else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [he, Fintype.sum_sum_type, retainedValue]
  push_cast
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun g _ => ?_)
  · rcases hb u hu i with hi|hi <;> simp [coinValue,hi]
  · by_cases hg : g ∈ K <;> simp [coinValue,hg]

variable {T A p u} {x : Agent s → ℝ}

theorem retained_lower (h : Feasible T) (a : ExchangeTree.Partition T A)
    (hs : SupportedSchedule T p) (hb : BinarySchedule p)
    (hx : ∀ i, x i = 0 ∨ x i = 1) (he : ∀ i, x i = 1 → 0 < (T [i]).mass)
    (hm : selectionMark T A x p < 1) (hu : u ∈ forestNodes x p) :
    1/32 ≤ retainedValue T A p (overloaded T A (forestNodes x p)) u := by
  let L := forestNodes x p
  let B := overloaded T A L
  have hv := recover_bounds h a hs hb hx he hm
  have hl := (forest_live h hs he u hu).1
  have hr := hv.1 u hu
  rw [value_split T A p B u hb hl.2.1] at hr
  have hc : (∑ g ∈ B, (charge T A u g : ℝ) / 4) < 1/32 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hv.2.2
    intro g _
    obtain ⟨i,hi⟩ := List.get_of_mem hu
    rw [← hi]
    exact Finset.single_le_sum (fun j _ => node_charge_bound h a
      (forest_live h hs he _ (L.get_mem j)).1 g) (Finset.mem_univ i)
  have hb' : 1/32 ≤ (retainedValue T A p B u : ℝ) := by linarith only [hr,hc]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hb'

end SantaClaus
