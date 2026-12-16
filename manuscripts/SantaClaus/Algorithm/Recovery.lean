import SantaClaus.Algorithm.DeterministicMark
import SantaClaus.Algorithm.SelectedBounds

/-! Read all deterministic guarantees from a value of the estimator below one. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s}
    {A : Parts s} {p : CoinPlan s} {x : Agent s → ℝ}

def realizedLoad (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (L : List (History s)) (g : Good s) := ∑ i, (d T A (L.get i) g : ℝ)

def overloaded (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (L : List (History s)) := Finset.univ.filter fun g =>
  (congestionSC s.I.n s.h : ℝ) < realizedLoad T A L g

theorem recover_bounds (h : Feasible T) (a : ExchangeTree.Partition T A)
    (hs : SupportedSchedule T p) (hb : BinarySchedule p)
    (hx : ∀ i, x i = 0 ∨ x i = 1) (he : ∀ i, x i = 1 → 0 < (T [i]).mass)
    (hm : selectionMark T A x p < 1) :
    let L := forestNodes x p
    (∀ u ∈ L, 1/16 < ∑ e, coinValue T A p u e) ∧
    (∀ g ∈ monitored s, realizedLoad T A L g ≤ congestionSC s.I.n s.h) ∧
    (∑ g ∈ overloaded T A L, ∑ i, (charge T A (L.get i) g : ℝ)/4) < 1/32 := by
  intro L
  have hl (i : Fin L.length) : NodeLive T x (L.get i) :=
    (forest_live h hs he _ (L.get_mem i)).1
  rw [selectionMark_eq A h hs hb hx he] at hm
  have hd (g : Good s) (_ : g ∈ Finset.univ) (i : Fin L.length) (_ : i ∈ Finset.univ) :=
    node_load_bound h a (hl i) g
  have hv := treeMark_recover (n := s.I.n) (h := s.h)
    (Finset.univ (α := Fin L.length)) (monitored s) (Finset.univ (α := Good s))
    (fun i => coinValue T A p (L.get i)) (fun _ => Finset.univ)
    (fun g i => (d T A (L.get i) g : ℝ)) (fun g i => (d T A (L.get i) g : ℝ))
    (fun g => ∑ i, (charge T A (L.get i) g : ℝ) / 4)
    (fun i _ e _ => node_value_bound h a hb (hl i) e)
    (fun g _ => hd g (Finset.mem_univ _)) hd
    (fun g _ => Finset.sum_nonneg fun i _ => node_charge_bound h a (hl i) g) hm
  refine ⟨?_,hv.2⟩
  intro u hu
  obtain ⟨i,rfl⟩ := List.get_of_mem hu
  exact hv.1 i (Finset.mem_univ _)

end SantaClaus
