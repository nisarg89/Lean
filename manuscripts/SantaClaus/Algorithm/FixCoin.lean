import SantaClaus.Algorithm.TreeAverage
import SantaClaus.Algorithm.InitialEstimate

/-! Each conditional choice can be made without increasing the estimator. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (x : Agent s → ℝ)

theorem selectionMark_average (p : CoinPlan s) (v : History s) (i : Agent s) :
    CoinAverage (p v i) (fun t => selectionMark T A x (vary p v i t)) := by
  let q (g : Good s) (t : ℝ) := ∏ j, keepMoment (x j)
    (loadTree T A (vary p v i t) g [j] (s.h-1))
  have hb := CoinAverage.total (p := p v i) (monitored s) (fun g t => (q g t).fst)
    (fun g _ => (forest_average T A p v i x g).1)
  have hw := CoinAverage.total (p := p v i) Finset.univ (fun g t => (q g t).snd)
    (fun g _ => (forest_average T A p v i x g).2)
  have hv := CoinAverage.total (p := p v i) Finset.univ
    (fun j t => firstValue T A (vary p v i t) j * x j)
    (fun j _ => (valueTree_average T A p v i [j] (s.h-1)).mul
      (FixedCoin.average (f := fun _ => x j) (fun _ => rfl)) (.inr (fun _ => rfl)))
  unfold selectionMark initialMark treeMark
  simp only [div_eq_mul_inv]
  exact hv.add ((hb.add (hw.scale 32)).mul
    (FixedCoin.average (f := fun _ => ((2:ℝ)^(congestionSC s.I.n s.h / 16))⁻¹)
      (fun _ => rfl)) (.inr fun _ => rfl))

def fixCoin (p : CoinPlan s) (v : History s) (i : Agent s) : CoinPlan s :=
  if p v i = 0 ∨ selectionMark T A x (vary p v i 0) ≤ selectionMark T A x (vary p v i 1)
  then vary p v i 0 else vary p v i 1

theorem fixCoin_small (p : CoinPlan s) (v : History s) (i : Agent s)
    (h : 0 ≤ p v i ∧ p v i ≤ 1) :
    selectionMark T A x (fixCoin T A x p v i) ≤ selectionMark T A x p := by
  have hm := (selectionMark_average T A x p v i).choose h.1 h.2
  simp only [vary_restore] at hm
  unfold fixCoin
  split
  · next he =>
      rcases he with hz|hl
      · rw [← hz, vary_restore]
      · rwa [min_eq_left hl] at hm
  · next he =>
      have hr := le_of_not_ge (not_or.mp he).2
      rwa [min_eq_right hr] at hm

end SantaClaus
