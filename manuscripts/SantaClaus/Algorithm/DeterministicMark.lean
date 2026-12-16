import SantaClaus.Algorithm.NodeLiveness
import SantaClaus.Algorithm.MomentList

/-! The conditional objective equals the realized estimator once the coins
are fixed. A selected node has normalized mass one. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} (A : Parts s)
    {p : CoinPlan s} {x : Agent s → ℝ}

def realizedMark (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (p : CoinPlan s) (L : List (History s)) :=
  let W := fun g => ∑ i, (charge T A (L.get i) g : ℝ) / 4
  let B := fun g => loadMark Finset.univ (fun i => (d T A (L.get i) g : ℝ))
  treeMark s.I.n s.h
    (∑ i, valueMark (lossSC s.I.n s.h) Finset.univ (coinValue T A p (L.get i)))
    (∑ g ∈ monitored s, B g) (∑ g, W g * B g)

theorem selectionMark_eq (h : Feasible T) (hs : SupportedSchedule T p)
    (hb : BinarySchedule p) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (he : ∀ i, x i = 1 → 0 < (T [i]).mass) :
    selectionMark T A x p = realizedMark T A p (forestNodes x p) := by
  let L := forestNodes x p
  have hv : (∑ i, firstValue T A p i * x i) =
      ∑ i, valueMark (lossSC s.I.n s.h) Finset.univ (coinValue T A p (L.get i)) := by
    rw [← forest_value T A hb hx, ← sum_positions L]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hl := (forest_live h hs he (L.get i) (L.get_mem i)).1
    have hm : ownMass T (L.get i) = 1 := by
      rw [ownMass, ite_eq_right hl.1, div_self hl.2.2.1.ne']
    rw [localValue,hm,Rat.cast_one,one_mul]
  let W := fun g => ∑ i, (charge T A (L.get i) g : ℝ) / 4
  let B := fun g => loadMark Finset.univ (fun i => (d T A (L.get i) g : ℝ))
  have hm (g : Good s) : (∏ i, keepMoment (x i) (firstMoment T A p g i)) =
      (B g,W g * B g) := (forest_load T A hb hx g).symm.trans (moment_positions T A L g)
  unfold selectionMark initialMark
  simp_rw [hv,hm]
  rfl

end SantaClaus
