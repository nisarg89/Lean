import SantaClaus.Algorithm.PathRate
import SantaClaus.Algorithm.NodeShift

/-! Exact reward and upper load of the retained portions of one tape. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (L : History s → Tape s)
    (p : CoinPlan s) (K : Finset (Good s)) (u : History s)

theorem reward_integral :
    integrate (L u) (fun σ => pathRate T p K u σ * reward u σ) =
      (∑ i, childRate T p u i * (parts L).childValue u i) +
      ∑ g, freeRate T K u g * (parts L).freeValue u g := by
  have he : (fun σ => pathRate T p K u σ * reward u σ) = fun σ =>
      (∑ i, childRate T p u i * (mark (terminal σ = some i) * reward u σ)) +
      ∑ g, freeRate T K u g * (mark (terminal σ = none ∧ σ.symm none = some g) * reward u σ) := by
    funext σ
    rw [pathRate_split,add_mul,Finset.sum_mul,Finset.sum_mul]
    simp only [mul_assoc]
  rw [he,linear,linear_sum,linear_sum]
  simp only [linear_mul,parts]

theorem visit_budget (h : Local u (T u)) (g : Good s) (σ : PathSplit.Cycle s) :
    pathRate T p K u σ * mark (g ∈ path σ) ≤
      (∑ i, childRate T p u i * mark (terminal σ = some i ∧ g ∈ path σ)) +
      (T u).mass⁻¹ / 4 * mark (terminal σ = none ∧ g ∈ path σ) := by
  by_cases hg : g ∈ path σ
  · have hm := h.mass
    cases he : terminal σ with
    | some i => simp [pathRate,he,mark,hg,mul_ite]
    | none =>
      simp only [pathRate,he,mark,hg]
      cases hv : σ.symm none with
      | none =>
        simp
        positivity
      | some j =>
        by_cases hj : j ∈ K
        · simp [freeRate,hj]
          positivity
        · simp [freeRate,hj]
  · simp [mark,hg]

theorem visit_integral (h : Local u (T u)) (ht : GreedyTrace (matrix (T u)) (L u))
    (hne : u ≠ []) (g : Good s) :
    integrate (L u) (fun σ => pathRate T p K u σ * mark (g ∈ path σ)) ≤
      nextTotal p (fun v => incoming T (parts L) v g) u +
        freeLoad T (parts L) u g / 4 := by
  refine (monotone ht _ _ (fun σ _ => visit_budget T p K u h g σ)).trans ?_
  rw [linear, linear_sum, linear_mul]
  refine le_of_eq (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [linear_mul,incoming,ite_eq_right hne]
    by_cases hi : p u i = 1
    · simp only [childRate,hi,ite_true,parts,div_eq_mul_inv]
      exact mul_comm _ _
    · simp [childRate,hi]
  · unfold freeLoad
    simp only [parts,div_eq_mul_inv]
    ring

end SantaClaus
