import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleGridSolution
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedFaceSampleWords
import Lax109476Proofs.RamReadMatrix

/-! Every input has a successful numbered supported LP, and every returned positive-weight allocation satisfies Theorem 5. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndexedFractionalWitness
open DivisibleSupportedLaxProgram Lax109476Proofs.WordDecoding Lax109476.RationalEncoding
open IndexedComparisonCoverage IndexedMiddleWord
variable {p : ℕ}
noncomputable def x (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (k : Code p a.m) :=
  point a.values (ComparisonRawInput.R (instanceOf a)) k
noncomputable def query (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m) (k : Code p a.m) : Input :=
  ⟨p+1,a.m,by omega,hm,a.values,fun i=>x a k (.inl (.inl i)),comparisonPotential 0 (comparisonMarginPoint (x a k))⟩
theorem complete (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m) :
    ∃k : Code p a.m,(∀i,0<(query a hm k).beta i) ∧ (DivisibleSupportedLaxActualCallTM2.solution (query a hm k)).isSome := by
  let I := instanceOf a
  obtain ⟨y,mass,env,po⟩ := exists_divisibleEFPO (Nat.zero_lt_succ p) (fun i g=>(a.values i g:ℝ))
  have bounds := ComparisonRawInput.radius_bounds I
  obtain ⟨β,ζ,q,pos,norm,anch,bnd,dual,_,val⟩ := exists_boxed_normalized_divisible_dual_of_pareto
    (Nat.zero_lt_succ p) hm (fun i g=>(a.values i g:ℝ)) y mass po 0 (ComparisonRawInput.V I:ℝ) bounds.1
  have br (i : Fin (p+1)) : |ζ i| ≤ (ComparisonRawInput.R I:ℝ) := by rw [bounds.2]; exact bnd i
  obtain ⟨k,hp,_,face⟩ := IndexedComparisonCoverage.covers a.values (ComparisonRawInput.R I) β ζ pos norm anch br
  refine ⟨k,hp,?_⟩
  let LP := query a hm k
  have eq : comparisonFaceSign a.values β ζ = comparisonFaceSign a.values (fun i=>(LP.beta i:ℝ)) (fun i=>(LP.zeta i:ℝ)) := face.symm
  have hf := divisible_supportedFace_of_optimal_dual (fun i g=>(a.values i g:ℝ)) β ζ q y mass dual val.symm
  have hs := divisibleSupportedFace_of_same_comparisonFaceSign a.values β ζ _ _ y eq hf
  exact Option.isSome_iff_ne_none.mpr (DivisibleSupportedLaxActualCallTM2.solution_complete LP (real_feasible LP y mass env hs))
theorem sound (q : Input) (pos : ∀i,0<q.beta i) (found : (DivisibleSupportedLaxActualCallTM2.solution q).isSome) :
    ∃ y : Fin q.n→Fin q.m→ℚ, DivisibleSupportedLaxActualCallTM2.answerWords q=1::encodeRows y ∧
      IsEqualMassFractional (fun i g=>(y i g:ℝ)) ∧ IsDivisibleEF (fun i g=>(q.values i g:ℝ)) (fun i g=>(y i g:ℝ)) ∧
        IsDivisiblePO (fun i g=>(q.values i g:ℝ)) (fun i g=>(y i g:ℝ)) := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp found
  let y := allocation q v
  refine ⟨y,?_,face_EF_PO q pos v (DivisibleSupportedLaxActualCallTM2.solution_feasible q v hv)⟩
  simp only [DivisibleSupportedLaxActualCallTM2.answerWords,hv,List.cons.injEq,true_and]
  rw [Lax109476Proofs.RamReadMatrix.encodeRows_flat]
  congr 1
  funext t
  have h := finProdFinEquiv.apply_symm_apply t
  change v t=v (finProdFinEquiv (finProdFinEquiv.symm t))
  rw [h]
end FairDivision.FE.MixedManna.IndexedFractionalWitness
