import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.PerturbedSearchRadius
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.OriginalAllocationChecks
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedFractionalWitness
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentRationalCandidates
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.RealArgmaxFewTies

/-! One indexed perturbed face admits the original welfare witness and has only linearly many extra winners. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.OriginalIndexedWitness
open FairDivision.Optimization
variable {p m : ℕ}
def original (v : Fin (p+1)→Fin m→ℚ) (hm : p+1 ≤ m) : UniformProductPreprocessorRAM.Input :=
  ⟨p+1,m,Nat.zero_lt_succ _,hm,v⟩
def table (v : Fin (p+1)→Fin m→ℚ) (hm : p+1 ≤ m) : DivisibleFixedAgentSeedTM2.Input (p+1) :=
  ⟨m,OrdinaryPerturbationData.perturbed (original v hm)⟩
noncomputable def winners (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (k : IndexedComparisonCoverage.Code p a.m) :=
  rationalFaceRecipients 0 a.values (IndexedFractionalWitness.x a k)
theorem contains (v : Fin (p+1)→Fin m→ℚ) (hm : p+1 ≤ m) :
    let a:=table v hm
    ∃ k : IndexedComparisonCoverage.Code p m, ∃ A : Allocation (p+1) m,
      OriginalAllocationChecks.good v A ∧ (∀g,A g∈winners a k g) ∧
      (∑g,((winners a k g).card-1))≤2*(p+1) := by
  classical
  let u:=original v hm
  let a:=table v hm
  let I:=IndexedMiddleWord.instanceOf a
  let R:=ComparisonRawInput.R I
  let V:=rationalTableValueBound (OrdinaryProductWords.scaled u)
  have reg:=OrdinaryPerturbationData.regular u (0:Fin (p+1))
  obtain ⟨A,β,ζ,floor,norm,anchor,box,owners,res,ef,po⟩ :=
    exists_fixedAgentNearbyRationalFaceWitness (Nat.zero_lt_succ p) hm (OrdinaryProductWords.scaled u) a.values 0 reg.2
  let br (i:Fin (p+1)) : ℝ:=β i
  let zr (i:Fin (p+1)) : ℝ:=ζ i
  have rho : 0<fixedAgentRhoQ (p+1) m V := by unfold fixedAgentRhoQ; positivity
  have pos (i:Fin (p+1)) : 0<br i := by dsimp [br];exact_mod_cast rho.trans_le (floor i)
  have sum : ∑i,br i=1 := by dsimp [br];exact_mod_cast norm
  have anc : zr 0=0 := by dsimp [zr];exact_mod_cast anchor
  have radius : 2*((V+1:ℕ):ℝ)≤(R:ℝ) := PerturbedSearchRadius.radius_bound u
  have bounded (i:Fin (p+1)) : |zr i|≤(R:ℝ) := by
    apply le_trans _ radius
    dsimp [zr];exact_mod_cast box i
  obtain ⟨k,_,_,sgn⟩:=IndexedComparisonCoverage.covers a.values R br zr pos sum anc bounded
  have eq : winners a k=realMaximizingAgents a.values br zr := by
    funext g
    unfold winners rationalFaceRecipients
    rw [rationalMaximizingAgents_eq_real]
    exact realMaximizingAgents_eq_of_comparisonFaceSign_eq a.values _ _ _ _ sgn g
  refine ⟨k,A.1,⟨A.2,(fixedAgentProductScaled_ef11_iff v A.1).mp ef,(fixedAgentProductScaled_fpo_iff v A.1).mp po,
    fun div=>(fixedAgentProductScaled_swapEF_iff v A.1).mp (swapEF_of_fairnessResidual_nonpos _ hm div _ A res)⟩,?_,?_⟩
  · rw [eq]
    exact Fintype.mem_piFinset.mp owners
  · rw [eq]
    exact (real_argmax_extra_choices_le 0 a.values reg.1 br zr pos).trans (Nat.sub_le _ _)
end FairDivision.FE.MixedManna.OriginalIndexedWitness
