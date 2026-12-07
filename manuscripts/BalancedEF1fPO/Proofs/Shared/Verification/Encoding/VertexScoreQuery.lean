import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexProgram
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowWordCalls

/-! Every decoded winner of the two flow LPs maximizes the exact addendum vertex score. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.VertexScoreQuery
open FairDivision.Optimization VertexNetwork VertexAssignment VertexProgram BoundedFlowProgram BoundedFlowQueries
open Lax109476.RationalEncoding Lax109476.RationalCertificates Lax109476Proofs.RamUniformSolver
variable {n m : ℕ}
def encodeFlow {H : ℕ} (x : Arc n m H → ℚ) (e : Fin (edges n m H)) := x ((ac n m H).symm e)
private theorem decode_encode {H : ℕ} (x : Arc n m H → ℚ) : decode (encodeFlow x)=x := by
  funext a
  simp [encodeFlow,decode]
private theorem realizing (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ)
    (A : Allocation n m) (hA : IntegralFeasible L (r+1:ℕ) A) :
    let D:=data L r v w p eta
    ∃ y, BoundedRationalFlowFeasible D.tail D.head D.supply D.cap y ∧
      (boundedFlowObjective D.primary y:ℝ)=score (r+1) (toReal v) (fun i => (w i:ℝ)) (fun g => (p g:ℝ)) eta A := by
  obtain ⟨rank,fit,eq⟩ := RankedScore.attain v w p eta A (fun i => by exact_mod_cast (hA i).2)
  let W : Chosen n m (r+1) := fun g => (A g,rank g)
  let y:=encodeFlow (embed p L W)
  have form : decode y=embed p L W := decode_encode _
  have fy := (feasible_iff L r v w p eta y).mpr (form ▸ VertexAssignment.insert p L W ((fits p W).mpr fit) hA)
  have hm : marked (decode y) W := by rw [form]; exact fun _ _ => rfl
  exact ⟨y,fy,(congrArg (fun z : ℚ => (z:ℝ)) (score_of_marks L r v w p eta y W hm)).trans eq⟩

theorem feasible (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ)
    (h : ∃ A : Allocation n m, IntegralFeasible L (r+1:ℕ) A) :
    let D:=data L r v w p eta
    ∃ y, BoundedRationalFlowFeasible D.tail D.head D.supply D.cap y := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨y,hy,_⟩ := realizing L r v w p eta A hA
  exact ⟨y,hy⟩
theorem winner (L r : ℕ) (hLH : L≤r+1) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ)
    (eta : ℚ) (heta : 0≤eta) (x : Fin (edges n m (r+1)) → ℚ) :
    let D:=data L r v w p eta
    BoundedRationalFlowFeasible D.tail D.head D.supply D.cap x → BoundedFlowUniqueOptimum.IntegralFlow x →
    (∀ y, BoundedRationalFlowFeasible D.tail D.head D.supply D.cap y →
        boundedFlowObjective D.primary y ≤ boundedFlowObjective D.primary x) →
    ∃ W : Chosen n m (r+1), marked (decode x) W ∧ IntegralFeasible L (r+1:ℕ) (owner W) ∧
      ∀ B : Allocation n m, IntegralFeasible L (r+1:ℕ) B →
        score (r+1) (toReal v) (fun i => (w i:ℝ)) (fun g => (p g:ℝ)) eta B ≤
        score (r+1) (toReal v) (fun i => (w i:ℝ)) (fun g => (p g:ℝ)) eta (owner W) := by
  intro D hx hi hbest
  have ft := (feasible_iff L r v w p eta x).mp hx
  obtain ⟨W,hm,inj,hq⟩ := extract p L hLH (decode x) ft (fun a => hi (ac n m (r+1) a))
  refine ⟨W,hm,hq,?_⟩
  intro B hB
  obtain ⟨y,hy,eq⟩ := realizing L r v w p eta B hB
  have cmp : (boundedFlowObjective D.primary y:ℝ)≤(boundedFlowObjective D.primary x:ℝ) := by
    exact_mod_cast hbest y hy
  rw [←eq]
  apply cmp.trans
  rw [show boundedFlowObjective D.primary x=RankedScore.pay v w p eta (owner W) (fun g => (W g).2) from
    score_of_marks L r v w p eta x W hm]
  exact RankedScore.upper v w p eta heta _ _ ((fits p W).mp inj)
end FairDivision.FE.MixedManna.Interval.VertexScoreQuery
