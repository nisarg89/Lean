import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexInputs
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexProgram
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP
import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP

/-! Find each item's unique occupied arc in the actual second rational primal reply. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.VertexOwnerRead
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open Lax109476.RationalEncoding Lax109476.RationalCertificates VertexProgram VertexAssignment
abbrev W := List Bool
def idx (z : W) := (pairSnd z).length
def source (z : W) := pairFst z
def options (itemQuery : W) :=
  let q:=source (pairFst itemQuery)
  VertexInputs.N q*VertexInputs.high q
def arcIndex (trial : W) := idx trial+options (pairFst trial)*idx (pairFst trial)
def reply (trial : W) := pairSnd (pairFst (pairFst trial))
noncomputable def ok (trial : W) : Prop := OptimalPrimalWordFP.read arcIndex reply trial=rat 1
noncomputable instance : DecidablePred ok := fun _ => inferInstanceAs (Decidable (_ = _))
noncomputable def choice := BoundedCandidateSearchFP.index options ok
noncomputable def count (itemQuery : W) :=
  choice itemQuery / VertexInputs.high (source (pairFst itemQuery))
noncomputable def output := emit (fun z => VertexInputs.M (source z)) (fun z => List.replicate (count z) true ++ [false])
theorem choice_unary : UnaryFn choice := by
  have src : (fun z => source (pairFst z))∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have n := VertexInputs.dimensions.1.comp src
  have h := VertexInputs.dimensions.2.2.1.comp src
  have opt : UnaryFn options := n.mul h
  have i : UnaryFn idx := UnaryFn.index
  have atC : UnaryFn arcIndex := i.add ((opt.comp Cobham.fstBlock_mem_FP).mul (i.comp Cobham.fstBlock_mem_FP))
  have rep : reply∈FP := mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP) Cobham.sndBlock_mem_FP
  have good : FPPred ok := FPWordPredicates.wordEq (OptimalPrimalWordFP.read_fp atC rep) (constFn_mem_FP _)
  exact opt.find good
theorem count_unary : UnaryFn count := by
  have src : (fun z => source (pairFst z))∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  exact choice_unary.div (VertexInputs.dimensions.2.2.1.comp src)
theorem output_fp : output∈FP := by
  exact emit_fp (VertexInputs.dimensions.2.1.comp (show source∈FP from Cobham.fstBlock_mem_FP))
    (Cobham.appendFn_mem_FP count_unary.mem_FP (constFn_mem_FP _))
theorem choice_exact {n m r d : ℕ} (q : W) (hn : VertexInputs.N q=n) (hh : VertexInputs.high q=r+1)
    (x : Fin (edges n m (r+1)+2) → ℚ) (f : Fin d → ℚ)
    (W₀ : Chosen n m (r+1)) (hmk : marked (decode (BoundedFlowProgram.flow (BoundedFlowQueries.named x))) W₀)
    (g : Fin m) : choice (child (pair q (block (encodeCertificate (.optimal x f)))) g.val)=(finProdFinEquiv (W₀ g)).val := by
  let word:=block (encodeCertificate (.optimal x f))
  let z:=child (pair q word) g.val
  let a: Fin (n*(r+1)) := finProdFinEquiv (W₀ g)
  have size : options z=n*(r+1) := by simp [options,source,z,child,hn,hh]
  have t (j : ℕ) (hj : j<n*(r+1)) : ok (child z j) ↔ j=a.val := by
    let s : VertexNetwork.Choice n (r+1) := finProdFinEquiv.symm ⟨j,hj⟩
    let e := ac n m (r+1) (.inl (g,s))
    let col : Fin (edges n m (r+1)+2) := finSumFinEquiv (.inl e)
    have code : (finProdFinEquiv s).val=j := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨j,hj⟩)
    have colEq : col.val=(finProdFinEquiv s).val+n*(r+1)*g.val := rfl
    have indexEq : arcIndex (child z j)=col.val := by
      rw [colEq,code]
      simp [arcIndex,z,idx,options,source,child,hn,hh]
    have got:=OptimalPrimalWordFP.read_correct x f col arcIndex reply (child z j) indexEq
      (by simp [z,child,reply,word];rfl)
    have mark : x col=if W₀ g=s then 1 else 0 := hmk g s
    change OptimalPrimalWordFP.read arcIndex reply (child z j)=rat 1 ↔ j=a.val
    rw [got,mark]
    by_cases yes : W₀ g=s
    · have hcode : a.val=j := by rw [show a=finProdFinEquiv s from congrArg finProdFinEquiv yes,code]
      simp [yes,hcode]
    · have no : j≠a.val := by
        intro eq
        apply yes
        apply finProdFinEquiv.injective
        apply Fin.ext
        exact eq.symm.trans code.symm
      simp only [if_neg yes,no,iff_false]
      decide
  have exactIndex : BoundedCandidateSearchFP.index options ok z=a.val := by
    have qok := BoundedCandidateSearchFP.correct options ok pairSnd (fun out => out.length=a.val) z
      ⟨a.val,by rw [size]; exact a.isLt,(t _ a.isLt).mpr rfl⟩ (fun j hj hpass => by
        have eq: j=a.val := (t j (size ▸ hj)).mp hpass
        simpa only [child,pairSnd_pair,List.length_replicate] using eq)
    simpa only [BoundedCandidateSearchFP.output,child,pairSnd_pair,List.length_replicate] using qok
  exact exactIndex
theorem count_exact {n m r d : ℕ} (q : W) (hn : VertexInputs.N q=n) (hh : VertexInputs.high q=r+1)
    (x : Fin (edges n m (r+1)+2) → ℚ) (f : Fin d → ℚ)
    (W₀ : Chosen n m (r+1)) (hmk : marked (decode (BoundedFlowProgram.flow (BoundedFlowQueries.named x))) W₀)
    (g : Fin m) : count (child (pair q (block (encodeCertificate (.optimal x f)))) g.val)=(W₀ g).1.val := by
  rw [count,choice_exact q hn hh x f W₀ hmk g]
  simp only [child,source,pairFst_pair,hh,finProdFinEquiv_apply_val]
  rw [Nat.add_mul_div_left _ _ (Nat.succ_pos r),Nat.div_eq_of_lt (W₀ g).2.isLt,Nat.zero_add]
theorem output_exact {n m r d : ℕ} (q : W) (hn : VertexInputs.N q=n) (hm : VertexInputs.M q=m)
    (hh : VertexInputs.high q=r+1) (x : Fin (edges n m (r+1)+2) → ℚ) (f : Fin d → ℚ)
    (W₀ : Chosen n m (r+1)) (hmk : marked (decode (BoundedFlowProgram.flow (BoundedFlowQueries.named x))) W₀) :
    output (pair q (block (encodeCertificate (.optimal x f))))=allocationBits (owner W₀) := by
  let z:=pair q (block (encodeCertificate (.optimal x f)))
  have dim : VertexInputs.M (source z)=m := by simp [z,source,hm]
  change ((List.range (VertexInputs.M (source z))).flatMap (fun g => List.replicate (count (child z g)) true++[false]))=_
  rw [dim,List.flatMap_def,allocationBits]
  congr 1
  apply List.ext_getElem (by simp)
  intro g hg hg'
  have h : g < m := by simpa using hg
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  rw [count_exact q hn hh x f W₀ hmk ⟨g,h⟩]
  rfl
end FairDivision.FE.MixedManna.Interval.VertexOwnerRead
