import BalancedEF1fPO.Proofs.Shared.Pricing.VertexAllocationOracle
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.LabelColour

/-! Read the allocation and its own least-divergence label from the same optimal ranked-flow reply. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.RankLabel
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
abbrev W := List Bool
noncomputable def label (z : W) := LabelColour.colour (pair (pair (pairFst z) (VertexAllocationOracle.solve (pairFst z))) (pairSnd z))
theorem label_unary : UnaryFn label := by
  have f:=Cobham.fstBlock_mem_FP
  exact LabelColour.colour_unary.comp (mem_FP_pair (mem_FP_pair f (mem_FP_comp f VertexAllocationOracle.solve_fp)) Cobham.sndBlock_mem_FP)
theorem result {n m : ℕ} (hn : 0<n) (L r : ℕ) (hLH : L≤r+1) (v : Fin n → Fin m → ℚ)
    (w : Fin n → ℚ) (p : Fin m → ℚ) (eta d : ℚ) (he : 0≤eta)
    (hf : ∃ A : Allocation n m,IntegralFeasible L (r+1:ℕ) A) :
    let z:=VertexInputs.input L (r+1) v w p eta
    let u:=toReal v
    let a:=fun i=>(w i:ℝ)
    ∃ A : Allocation n m, ∃ i : Fin n, VertexAllocationOracle.ownerBits z=allocationBits A ∧
      label (pair z (rat d))=i.val ∧ IntegralFeasible L (r+1:ℕ) A ∧
      (∀ B, IntegralFeasible L (r+1:ℕ) B → score (r+1) u a (fun g=>(p g:ℝ)) eta B ≤ score (r+1) u a (fun g=>(p g:ℝ)) eta A) ∧
      ∀ j, orderedFlowDivergence (envyFlow u a (1/4) d) A i ≤ orderedFlowDivergence (envyFlow u a (1/4) d) A j := by
  let z:=VertexInputs.input L (r+1) v w p eta
  obtain ⟨y,f,reply,feas,int,best⟩:=VertexAllocationOracle.returns L r v w p eta hf
  obtain ⟨Q,hQ,hfQ,hopt⟩:=VertexScoreQuery.winner L r hLH v w p eta he _ feas int best
  obtain ⟨i,hi,hmin⟩:=LabelColour.colour_correct hn _ v (VertexAssignment.owner Q) w d (LabelSource.spells L r v w p eta d y f Q hQ)
  obtain ⟨hN,hM,hH,_⟩:=VertexInputs.on_input L (r+1) v w p eta
  refine ⟨_,i,?_,?_,hfQ,hopt,hmin⟩
  · change VertexOwnerRead.output (pair z (VertexAllocationOracle.solve z))=_
    rw [show VertexAllocationOracle.solve z=_ from reply]
    exact VertexOwnerRead.output_exact z hN hM hH y f Q hQ
  · simpa only [label,pairFst_pair,pairSnd_pair,reply] using hi
end FairDivision.FE.MixedManna.Interval.RankLabel
