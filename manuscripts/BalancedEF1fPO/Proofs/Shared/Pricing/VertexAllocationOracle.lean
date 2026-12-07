import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexFieldWords
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexOwnerRead
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexScoreQuery

/-! A uniform polynomial-time allocation maximizing the signed-rank interval vertex score. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.Interval.VertexAllocationOracle
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
abbrev W := List Bool
noncomputable def initial (z : W) := BoundedFlowWordProgram.word VertexFieldWords.fields false (pair z (rat 0))
noncomputable def finalTable := BoundedFlowWordProgram.word VertexFieldWords.fields true
noncomputable def solve := BoundedFlowWordCalls.runBoth VertexFieldWords.arcCount initial finalTable
noncomputable def ownerBits (z : W) := VertexOwnerRead.output (pair z (solve z))
theorem solve_fp : solve∈FP := by
  have hf:=VertexFieldWords.poly
  have first : initial∈FP := mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP (rat 0)))
    (BoundedFlowWordProgram.word_fp VertexFieldWords.fields hf false)
  exact BoundedFlowWordCalls.runBoth_fp hf.hk first (BoundedFlowWordProgram.word_fp VertexFieldWords.fields hf true)
theorem owner_fp : ownerBits∈FP := by
  exact mem_FP_comp (mem_FP_pair id_mem_FP solve_fp) VertexOwnerRead.output_fp
theorem returns {n m : ℕ} (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ)
    (eta : ℚ) (hf : ∃ A : Allocation n m,IntegralFeasible L (r+1:ℕ) A) :
    let z:=VertexInputs.input L (r+1) v w p eta
    let D:=VertexProgram.data L r v w p eta
    let k:=VertexProgram.edges n m (r+1)
    let b:=VertexProgram.nodes n m (r+1)
    ∃ y : Fin (k+2)→ℚ, ∃ f : Fin (BoundedFlowProgram.nr b k)→ℚ,
      solve z=block (Lax109476.RationalEncoding.encodeCertificate (.optimal y f)) ∧
      let x:=BoundedFlowProgram.flow (BoundedFlowQueries.named y)
      BoundedRationalFlowFeasible D.tail D.head D.supply D.cap x ∧ BoundedFlowUniqueOptimum.IntegralFlow x ∧
      ∀ a,BoundedRationalFlowFeasible D.tail D.head D.supply D.cap a → boundedFlowObjective D.primary a≤boundedFlowObjective D.primary x := by
  let z:=VertexInputs.input L (r+1) v w p eta
  let D:=VertexProgram.data L r v w p eta
  let F:=VertexFieldWords.fields
  have sp:=VertexFieldWords.spells L r v w p eta
  obtain ⟨hb,hc⟩:=VertexProgram.small_caps L r v w p eta
  have hfeas:=VertexScoreQuery.feasible L r v w p eta hf
  exact BoundedFlowWordCalls.runBoth_exact D (VertexProgram.radix (r+1)) hb hc rfl hfeas
    VertexFieldWords.arcCount initial finalTable z sp.hk (BoundedFlowWordProgram.word_exact D none F z sp)
    (fun t => BoundedFlowWordProgram.word_exact D (some t) F z sp)
theorem correct {n m : ℕ} (L r : ℕ) (hLH : L≤r+1) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ)
    (eta : ℚ) (heta : 0≤eta) (hf : ∃ A : Allocation n m,IntegralFeasible L (r+1:ℕ) A) :
    let z:=VertexInputs.input L (r+1) v w p eta
    ∃ A : Allocation n m, ownerBits z=allocationBits A ∧ IntegralFeasible L (r+1:ℕ) A ∧
      ∀ B : Allocation n m,IntegralFeasible L (r+1:ℕ) B →
        score (r+1) (toReal v) (fun i => (w i:ℝ)) (fun g => (p g:ℝ)) eta B ≤
        score (r+1) (toReal v) (fun i => (w i:ℝ)) (fun g => (p g:ℝ)) eta A := by
  let z:=VertexInputs.input L (r+1) v w p eta
  obtain ⟨y,f,hs,hy,hi,ho⟩:=returns L r v w p eta hf
  obtain ⟨q,hq,hw,hbest⟩ := VertexScoreQuery.winner L r hLH v w p eta heta _ hy hi ho
  obtain ⟨hn,hm,hh,_⟩ := VertexInputs.on_input L (r+1) v w p eta
  refine ⟨VertexAssignment.owner q,?_,hw,hbest⟩
  change VertexOwnerRead.output (pair z (solve z))=_
  rw [show solve z=_ from hs]
  exact VertexOwnerRead.output_exact z hn hm hh y f q hq
end FairDivision.FE.MixedManna.Interval.VertexAllocationOracle
