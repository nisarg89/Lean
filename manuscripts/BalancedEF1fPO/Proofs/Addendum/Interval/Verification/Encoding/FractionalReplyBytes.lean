import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.NonnegativeOutput
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP

/-! Read the actual optimal primal and write its complete row-major public fractional allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace FairDivision.FE.MixedManna.Interval.FractionalReplyBytes
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open Lax109476.RationalEncoding Lax109476.RationalCertificates
abbrev W := List Bool
def input (n m:ℕ) (reply:W) := pair (pair (List.replicate n true) (List.replicate m true)) reply
def n (u:W) := (pairFst (pairFst u)).length
def m (u:W) := (pairSnd (pairFst u)).length
def col (z:W) := (pairSnd z).length+m (pairFst (pairFst z))*(pairSnd (pairFst z)).length
noncomputable def cell := NonnegativeOutput.output ∘ OptimalPrimalWordFP.read col (fun z=>pairSnd (pairFst (pairFst z)))
noncomputable def output := emit n (emit (fun z=>m (pairFst z)) cell)
theorem physical : output∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have t:=Cobham.sndBlock_mem_FP
  have ff:=mem_FP_comp f f
  have nn:UnaryFn n:=UnaryFn.length ff
  have mm:UnaryFn m:=UnaryFn.length (mem_FP_comp f t)
  have c:UnaryFn col:=UnaryFn.index.add ((mm.comp ff).mul (UnaryFn.index.comp f))
  have get:=OptimalPrimalWordFP.read_fp c (mem_FP_comp ff t)
  exact emit_fp nn (emit_fp (mm.comp f) (mem_FP_comp get NonnegativeOutput.output_fp))
private theorem emit_fin (k:ℕ) (f:ℕ→W) : (List.range k).flatMap f=(List.finRange k).flatMap (fun i=>f i.val):=by
  have v : List.range k=(List.finRange k).map Fin.val:=by
    apply List.ext_getElem (by simp)
    intro i hi hj; simp
  rw [v,List.flatMap_map]

theorem spells {n₀ m₀ k:ℕ} (x:Fin (n₀*m₀)→ℚ) (dual:Fin k→ℚ) (hx:∀c,0≤x c) :
    output (input n₀ m₀ (block (encodeCertificate (.optimal x dual))))=
      fractionalOutput (fun (i:Fin n₀) (g:Fin m₀)=>x (finProdFinEquiv (i,g))) := by
  let rep:=block (encodeCertificate (.optimal x dual))
  let z:=input n₀ m₀ rep
  have nn:n z=n₀:=by simp [n,z,input]
  have mm:m z=m₀:=by simp [m,z,input]
  have val (i:Fin n₀) (g:Fin m₀) : cell (child (child z i) g)=rationalEntryBits (x (finProdFinEquiv (i,g))):=by
    let t:=child (child z i) g
    have read:=OptimalPrimalWordFP.read_correct x dual (finProdFinEquiv (i,g)) col
      (fun u=>pairSnd (pairFst (pairFst u))) t (by simp only [col,t,child,pairFst_pair,pairSnd_pair,List.length_replicate,mm];rfl)
      (by simp [t,child,z,input,rep,block,chunk])
    unfold cell;rw [Function.comp_apply,read,NonnegativeOutput.spells _ (hx _)]
  change emit n (emit (fun z=>m (pairFst z)) cell) z=_
  rw [emit,nn,emit_fin]
  unfold fractionalOutput rationalTableBits
  congr 1
  funext i
  rw [emit,show m (pairFst (child z i.val))=m₀ by simp [child,mm],emit_fin]
  congr 1;funext g;exact val i g
end FairDivision.FE.MixedManna.Interval.FractionalReplyBytes
