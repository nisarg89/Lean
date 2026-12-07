import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SampleQuotaFlag
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SampleQuotaLinear
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! The complete original fractional feasibility query at an interval face, including every envy row. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FairDivision.FE.MixedManna.Interval.SampleAllocationProgram
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP BoundedLaxFieldsFP
abbrev W := List Bool
def input (a:DivisibleUniformRuntime.Input) (lo hi:ℚ) (y:Fin (a.n+a.n+1)→ℚ) :=
  pair (SampleRecipients.state a y) (pair (rat lo) (rat hi))
def s := pairFst
noncomputable def n (u:W) := get 0 (pairFst (s u))
noncomputable def m (u:W) := get 1 (pairFst (s u))
def idx (z:W) := (pairSnd z).length
noncomputable def envy (u:W) (k c:ℕ) :=
  let i:=k/n u
  let j:=k%n u
  let g:=c%m u
  let v:=SampleRecipients.val (fun _=>s u) (fun _=>i) (fun _=>g) []
  run .sub (if c/m u=j then v else rat 0) (if c/m u=i then v else rat 0)
noncomputable def a (u:W) (r c:ℕ) := by
  classical
  exact SampleRowAddress.outer (n u) (m u) r (fun k=>SampleQuotaLinear.coeff (n u) (m u) k c)
    (fun k=>if SampleQuotaFlag.flag (s u) (n u) (m u) k then run .sub (rat 0) (SampleQuotaLinear.coeff (n u) (m u) k c) else rat 0) (fun k=>envy u k c)
noncomputable def b (u:W) (r:ℕ) := by
  classical
  let ordinary:=SampleQuotaLinear.rhs (pairFst (pairSnd u)) (pairSnd (pairSnd u)) (n u) (m u)
  exact SampleRowAddress.outer (n u) (m u) r ordinary
    (fun k=>if SampleQuotaFlag.flag (s u) (n u) (m u) k then run .sub (rat 0) (ordinary k) else rat 0) (fun _=>rat 0)
noncomputable def program := table (fun u=>SampleLPReply.numRows (n u) (m u)) (fun u=>n u*m u)
  (fun z=>a (pairFst (pairFst z)) (idx (pairFst z)) (idx z)) (fun z=>b (pairFst z) (idx z)) (fun _=>rat 0)
theorem program_fp : program∈FP := by
  classical
  have f:=Cobham.fstBlock_mem_FP
  have t:=Cobham.sndBlock_mem_FP
  have nn:UnaryFn n:=(get_unary 0).comp (mem_FP_comp f f)
  have mm:UnaryFn m:=(get_unary 1).comp (mem_FP_comp f f)
  have qr {n m:W→ℕ} (hn:UnaryFn n) (hm:UnaryFn m) : UnaryFn (fun z=>SampleLPReply.qRows (n z) (m z)):=(hn.mul hm).add ((hm.add hm).add (hn.add hn))
  have h:=qr nn mm
  have rows:=h.add (h.add (nn.mul nn))
  have pairCells {u:W→W} {r c:W→ℕ} (hu:u∈FP) (hr:UnaryFn r) (hc:UnaryFn c) :
      (fun z=>a (u z) (r z) (c z))∈FP ∧ (fun z=>b (u z) (r z))∈FP:=by
    have hn:=nn.comp hu
    have hm:=mm.comp hu
    have q:=qr hn hm
    have qq:=q.add q
    have src:=mem_FP_comp hu f
    have l:=mem_FP_comp (mem_FP_comp hu t) f
    have h:=mem_FP_comp (mem_FP_comp hu t) t
    have ori:=SampleQuotaLinear.physical l h hn hm hr hc
    have cut:=SampleQuotaLinear.physical l h hn hm (hr.sub q) hc
    have mask:=SampleQuotaFlag.pred src hn hm (hr.sub q)
    have E:=hr.sub qq
    have vi:=(SampleRecipients.fields src (E.div hn) (hc.mod hm)).2.2.1
    have g:=hc.div hm
    have z:=constFn_mem_FP (rat 0)
    have ev:=run_mem_FP .sub ((FPPred.eq g (E.mod hn)).ite_mem_FP vi z) ((FPPred.eq g (E.div hn)).ite_mem_FP vi z)
    have before:=FPPred.lt hr q
    have middle:=FPPred.lt hr qq
    exact ⟨before.ite_mem_FP ori.1 (middle.ite_mem_FP (mask.ite_mem_FP (run_mem_FP .sub z cut.1) z) ev),
      before.ite_mem_FP ori.2 (middle.ite_mem_FP (mask.ite_mem_FP (run_mem_FP .sub z cut.2) z) z)⟩
  exact table_fp rows (nn.mul mm) (pairCells (mem_FP_comp f f) (UnaryFn.index.comp f) UnaryFn.index).1
    (pairCells f UnaryFn.index (UnaryFn.const 0)).2 (constFn_mem_FP _)
private theorem unpair {k t:ℕ} (i:Fin k) (g:Fin t) :
    (finProdFinEquiv (i,g)).val/t=i.val ∧ (finProdFinEquiv (i,g)).val%t=g.val:=by
  change (g.val+t*i.val)/t=i.val ∧ (g.val+t*i.val)%t=g.val
  simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt g.isLt),Nat.div_eq_of_lt g.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]

theorem spells (I:DivisibleUniformRuntime.Input) (hm:0<I.table.m) (lo hi:ℚ) (y:Fin (I.n+I.n+1)→ℚ) :
    program (input I lo hi y)=block (Lax109476.RationalEncoding.encodeProgram (SampleLPReply.program lo hi I.table.values (SampleRecipients.β y) (SampleRecipients.ζ y))) := by
  classical
  let U:=input I lo hi y
  let P:=SampleLPReply.program lo hi I.table.values (SampleRecipients.β y) (SampleRecipients.ζ y)
  have nd:n U=I.n:=by simp only [n,s,U,input,SampleRecipients.state,pairFst_pair,(ComparisonRawInput.dims I hm).1]
  have md:m U=I.table.m:=by simp only [m,s,U,input,SampleRecipients.state,pairFst_pair,(ComparisonRawInput.dims I hm).2]
  have src:s U=SampleRecipients.state I y:=by simp [s,U,input]
  have low:pairFst (pairSnd U)=rat lo:=by simp [U,input]
  have high:pairSnd (pairSnd U)=rat hi:=by simp [U,input]
  have mask (r:QuotaRow I.n I.table.m):=SampleQuotaFlag.correct I hm y r
  apply table_agrees _ _ _ _ _ U P (by rw [nd,md]) (by rw [nd,md]) _ _ (fun _=>rfl)
  · intro r c
    obtain ⟨r,rfl⟩:=(SampleLPReply.rowCode I.n I.table.m).surjective r
    obtain ⟨⟨j,g⟩,rfl⟩:=finProdFinEquiv.surjective c
    simp only [child,pairFst_pair,pairSnd_pair,idx,List.length_replicate,P,SampleLPReply.program,Equiv.symm_apply_apply]
    change a U _ _=rat _
    rw [a,nd,md,src,SampleRowAddress.outer_eq]
    rcases r with r | (r|⟨i,k⟩)
    · exact (SampleQuotaLinear.correct lo hi r (j,g)).1
    · simp only [mask,faceCoeff,(SampleQuotaLinear.correct lo hi r (j,g)).1]
      split <;> simp [run_rat,Op.eval]
    · have val:=(SampleRecipients.read (q:=fun _=>s U) (i:=fun _=>i.val) (g:=fun _=>g.val) [] I hm y i g src rfl rfl).2.2.1
      simp only [envy,nd,md,(unpair i k).1,(unpair i k).2,(unpair j g).1,(unpair j g).2,val,faceCoeff,Fin.ext_iff]
      split_ifs <;> simp [run_rat,Op.eval]
  · intro r
    obtain ⟨r,rfl⟩:=(SampleLPReply.rowCode I.n I.table.m).surjective r
    simp only [child,pairFst_pair,pairSnd_pair,idx,List.length_replicate,P,SampleLPReply.program,Equiv.symm_apply_apply]
    change b U _=rat _
    rw [b,nd,md,src,low,high,SampleRowAddress.outer_eq]
    rcases r with r|(r|⟨i,k⟩)
    · exact (SampleQuotaLinear.correct lo hi r (⟨0,I.positive⟩,⟨0,hm⟩)).2
    · simp only [mask,faceRight,(SampleQuotaLinear.correct lo hi r (⟨0,I.positive⟩,⟨0,hm⟩)).2]
      split <;> simp [run_rat,Op.eval]
    · rfl
end FairDivision.FE.MixedManna.Interval.SampleAllocationProgram
