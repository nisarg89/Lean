import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SampleRecipients
import FairDivision.Computation.Optimization.Convexity.SparseOwnerCodes
import FairDivision.Markets.FiniteAllocations.AllocationEncoding
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.RealArgmaxFewTies

/-! Sparse overrides of actual maximizing recipients, returning the original public owner encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace FairDivision.FE.MixedManna.Interval.SampleOwnerBytes
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP BoundedLaxFieldsFP
abbrev W := List Bool
def idx (u:W) := (pairSnd u).length
noncomputable def nn (u:W):=get 0 (pairFst (pairFst u))
noncomputable def mm (u:W):=get 1 (pairFst (pairFst u))
noncomputable def entry (t:W) :=
  let u:=pairFst t
  let g:=idx t
  let fallback:=SampleRecipients.winner (child (pairFst u) g)
  let i:=SparseOwnerCodes.owner (nn u) (mm u) (2*nn u) (idx u) g fallback
  List.replicate i true++[false]
noncomputable def output:=emit mm entry
theorem physical : output∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have ff:=mem_FP_comp f f
  have n:UnaryFn nn:=(get_unary 0).comp ff
  have m:UnaryFn mm:=(get_unary 1).comp ff
  have cnt:=UnaryFn.index.comp f
  have fallback:=SampleRecipients.maxima.1.comp (mem_FP_pair ff UnaryFn.index.mem_FP)
  have i:=SparseOwnerCodes.owner_unary (n.comp f) (m.comp f) ((UnaryFn.const 2).mul (n.comp f)) cnt UnaryFn.index fallback
  exact emit_fp m (Cobham.appendFn_mem_FP i.mem_FP (constFn_mem_FP [false]))

private theorem entry_child (u : W) (g : ℕ) : entry (child u g) =
    List.replicate (SparseOwnerCodes.owner (nn u) (mm u) (2*nn u) (idx u) g
      (SampleRecipients.winner (child (pairFst u) g))) true ++ [false] := by
  simp only [entry,child,idx,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem represents (a:DivisibleUniformRuntime.Input) (hm:0<a.table.m) (y:Fin (a.n+a.n+1)→ℚ) (A:Allocation a.n a.table.m) :
    let β:=fun i=>(SampleRecipients.β y i:ℝ)
    let ζ:=fun i=>(SampleRecipients.ζ y i:ℝ)
    let wins:=realMaximizingAgents a.table.values β ζ
    (∀g,A g∈wins g) → (∑g,((wins g).card-1))≤2*a.n →
    ∃ c<(a.n*a.table.m+1)^(2*a.n),output (child (SampleRecipients.state a y) c)=allocationBits A := by
  classical
  let S:=SampleRecipients.state a y
  let B i:ℝ:=SampleRecipients.β y i
  let Z i:ℝ:=SampleRecipients.ζ y i
  let wins:=realMaximizingAgents a.table.values B Z
  change (∀ g, A g ∈ wins g) → (∑ g, ((wins g).card-1)) ≤ 2*a.n → _
  intro hA hex
  let carry (g : Fin a.table.m) := Classical.choose (SampleRecipients.maximizes a hm y g)
  have num (g : Fin a.table.m) : SampleRecipients.winner (child S g.val)=(carry g).val :=
    (Classical.choose_spec (SampleRecipients.maximizes a hm y g)).1
  have top (g : Fin a.table.m) (j : Fin a.n) :
      SampleRecipients.β y j*a.table.values j g-SampleRecipients.ζ y j ≤
        SampleRecipients.β y (carry g)*a.table.values (carry g) g-SampleRecipients.ζ y (carry g) :=
    (Classical.choose_spec (SampleRecipients.maximizes a hm y g)).2.2 j
  have win (g:Fin a.table.m) : carry g∈wins g:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro j
    change (SampleRecipients.β y j:ℝ)*(a.table.values j g:ℝ)-(SampleRecipients.ζ y j:ℝ)≤
      (SampleRecipients.β y (carry g):ℝ)*(a.table.values (carry g) g:ℝ)-(SampleRecipients.ζ y (carry g):ℝ)
    exact_mod_cast top g j
  obtain ⟨code,limit,eq⟩:=SparseOwnerCodes.cover (k:=2*a.n) A carry ((SparseOwnerCodes.extra A carry wins hA win).trans hex)
  let u:=child S code
  have n:nn u=a.n:=by simp only [nn,u,S,child,SampleRecipients.state,pairFst_pair,(ComparisonRawInput.dims a hm).1]
  have m:mm u=a.table.m:=by simp only [mm,u,S,child,SampleRecipients.state,pairFst_pair,(ComparisonRawInput.dims a hm).2]
  have e (g:Fin a.table.m) : entry (child u g) = ownerBits (A g):=by
    have base : pairFst u = S := by simp [u,child]
    have c : idx u=code := by simp [idx,u,child]
    rw [entry_child,base,num,n,m,c,eq]
    rfl
  refine ⟨code,limit,?_⟩
  change emit mm entry u=(List.ofFn (fun g=>ownerBits (A g))).flatten
  rw [emit,m,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact e ⟨i,by simpa using hi⟩
end FairDivision.FE.MixedManna.Interval.SampleOwnerBytes
