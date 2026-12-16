import SantaClaus.Algorithm.Issued
import SantaClaus.Algorithm.PathAccounting
import SantaClaus.Algorithm.RetainedValue

/-! Exact utility and deletion checks on the emitted weighted path list. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff
variable {s : ExchangeInput}

def issuedUtility (s : ExchangeInput) (i : Agent s) (t : Weighted s) :=
  if t.2.1 = i then t.1 * (t.2.2.head?.elim 0 (s.I.v i)) else 0

def issuedLoad (s : ExchangeInput) (g : Good s) (t : Weighted s) :=
  if g ∈ t.2.2 then t.1 else 0

variable (T : History s → ExchangeTree.Flow s) (L : History s → Tape s)
    (p : CoinPlan s) (K : Finset (Good s))

theorem issued_utility_eq (i : Agent s) (v : History s) :
    ((issued T L p K (i :: v)).map (issuedUtility s i)).sum =
      retainedValue T (parts L) p K (i :: v) := by
  unfold issuedUtility
  rw [issued_value,reward_integral,retainedValue]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun g _ => ?_)
  · by_cases hj : p (i :: v) j = 1
    · simp only [childRate,hj,ite_true,childValue,div_eq_mul_inv]
      exact mul_comm _ _
    · simp [childRate,hj]
  · by_cases hg : g ∈ K
    · simp [freeRate,hg]
    · simp only [freeRate,ite_eq_right hg,charge,div_eq_mul_inv]
      ring

theorem issued_deleted (u : History s) (ht : GreedyTrace (matrix (T u)) (L u))
    (g : Good s) (hg : g ∈ K) (hm : s.M g = none) :
    ((issued T L p K u).map (issuedLoad s g)).sum = 0 := by
  unfold issuedLoad
  rw [issued_load,integrate]
  have hz : (L u).map (fun t =>
      scale s * t.1 * (pathRate T p K u t.2 * mark (g ∈ path t.2))) =
      (L u).map (fun _ => (0 : ℚ)) := by
    refine List.map_congr_left fun t h => ?_
    by_cases hp : g ∈ path t.2
    · rw [pathRate_deleted p K ht t.2 ⟨t.1,h⟩ hg hm hp, zero_mul, mul_zero]
    · simp [mark,hp]
  rw [hz]
  simp

theorem total_flatten {α : Type*} (l : List α) (f : α → List (Weighted s))
    (w : Weighted s → ℚ) : (((l.map f).flatten).map w).sum =
      (l.map fun x => ((f x).map w).sum).sum := by
  simp only [List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]

end SantaClaus
