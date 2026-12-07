import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.CoarseDyadicPerturbation
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP
import Lax109476Proofs.RamReadMatrix

/-! A physically funded writer for the entire perturbed profile in the sampled LP's exact input format. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KroneckerProfileWords
open Complexity Complexity.Tactic.PolyTime Optimization UniformLaxProgramFP RationalWordOpsFP BoundedLaxFieldsFP
open DivisibleUniformRuntime Lax109476Proofs.WordDecoding
abbrev W := List Bool
def source (raw : W) (s : ℕ) (pad : W) := pair raw (pair (List.replicate s true) pad)
def scale (z : W) := (pairFst (pairSnd z)).length
def room (z : W) := (pairSnd (pairSnd z)).length
noncomputable def nOf (z : W) := get 0 (pairFst z)
noncomputable def mOf (z : W) := get 1 (pairFst z)
def idx (z : W) := (pairSnd z).length
noncomputable def row (z : W) := idx z/mOf (pairFst z)
noncomputable def col (z : W) := idx z%mOf (pairFst z)
noncomputable def expOf (z : W) := CoarseDyadicPerturbation.precision (scale (pairFst z))*(col z+1)*
  min ((mOf (pairFst z)+1)^(row z)) (room (pairFst z))
noncomputable def cell (z : W) := run .add (ComparisonRawInput.entry (fun u=>pairFst (pairFst u)) row col z)
  (RationalWordInputsFP.dyadic (expOf z))
noncomputable def output (z : W) := field (nOf z) ++ field (mOf z) ++ emit (fun u=>nOf u*mOf u) cell z
theorem output_fp : output∈FP := by
  have f := Cobham.fstBlock_mem_FP
  have ff:=mem_FP_comp f f
  have sn:=Cobham.sndBlock_mem_FP
  have sc : UnaryFn scale := UnaryFn.length (mem_FP_comp sn f)
  have rm : UnaryFn room := UnaryFn.length (mem_FP_comp sn sn)
  have n : UnaryFn nOf := (get_unary 0).comp f
  have m : UnaryFn mOf := (get_unary 1).comp f
  have i : UnaryFn row := UnaryFn.index.div (m.comp f)
  have g : UnaryFn col := UnaryFn.index.mod (m.comp f)
  have S := sc.comp f
  have prec : UnaryFn (fun z=>CoarseDyadicPerturbation.precision (scale (pairFst z))) :=
    ((UnaryFn.const 20).add ((UnaryFn.const 2).mul S)).add (((UnaryFn.const 4).mul S).mul (((UnaryFn.const 6).add S).add S))
  have ex : UnaryFn expOf := (prec.mul (g.add (UnaryFn.const 1))).mul (((m.comp f).add (UnaryFn.const 1)).powMin i (rm.comp f))
  have cellFP : cell∈FP := run_mem_FP .add (ComparisonRawInput.entry_fp ff i g) (RationalWordInputsFP.dyadic_fp ex)
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (field_fp n) (field_fp m)) (emit_fp (n.mul m) cellFP)

theorem output_exact (a : Input) (hm : 0<a.table.m) (s : ℕ) (pad : W) (enough : (a.table.m+1)^a.n≤pad.length) :
    let v (i : Fin a.n) (g : Fin a.table.m) := a.table.values i g+
      (1/4:ℚ)^(CoarseDyadicPerturbation.precision s*Optimization.RowKroneckerCode.exponent i g)
    output (source (ComparisonRawInput.raw a) s pad)=block ([a.n,a.table.m]++encodeRows v) := by
  let z:=source (ComparisonRawInput.raw a) s pad
  let v (i : Fin a.n) (g : Fin a.table.m) := a.table.values i g+(1/4:ℚ)^(CoarseDyadicPerturbation.precision s*Optimization.RowKroneckerCode.exponent i g)
  have dim := ComparisonRawInput.dims a hm
  have n : nOf z=a.n := by simpa [z,source,nOf] using dim.1
  have m : mOf z=a.table.m := by simpa [z,source,mOf] using dim.2
  have c (i : Fin a.n) (g : Fin a.table.m) : cell (child z (finProdFinEquiv (i,g)))=rat (v i g) := by
    let u:=child z (finProdFinEquiv (i,g))
    have ix : idx u=g.val+a.table.m*i.val := by simp [idx,u,child]
    have it : row u=i.val := by simp [row,u,child,m,ix,show g.val/a.table.m=0 from Nat.div_eq_of_lt g.isLt,idx,Nat.add_mul_div_left _ _ hm]
    have ig : col u=g.val := by simp [col,u,child,m,idx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]
    have vs := ComparisonRawInput.entry_exact a hm (fun b=>pairFst (pairFst b)) row col u (by simp [u,z,source,child])
    have powle : (a.table.m+1)^i.val≤pad.length :=
      (Nat.pow_le_pow_right (by omega) i.isLt.le).trans enough
    have xp : expOf u=CoarseDyadicPerturbation.precision s*Optimization.RowKroneckerCode.exponent i g := by
      rw [expOf,it,ig]
      simp only [u,child,pairFst_pair,m]
      simp [z,source,scale,room,min_eq_left powle,Optimization.RowKroneckerCode.exponent,Nat.mul_assoc]
    change run .add _ _=_
    rw [vs,it,ig,RationalWordInputsFP.dyadic_rat,xp,run_rat]
    simp [ComparisonRawInput.extend,v,i.isLt,g.isLt,Op.eval]
  have q (j : Fin (a.n*a.table.m)) : cell (child z j)=rat (v (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
    obtain ⟨⟨i,g⟩,rfl⟩:=finProdFinEquiv.surjective j
    rw [Equiv.symm_apply_apply]; exact c i g
  have t := OptimalPrimalWordFP.emit_vector (fun b=>nOf b*mOf b) cell z _ (by rw [n,m]) q
  change output z=block ([a.n,a.table.m]++encodeRows v)
  rw [output,t,n,m,Lax109476Proofs.RamReadMatrix.encodeRows_flat]
  simp [block,field,chunk,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append,List.append_assoc]

end FairDivision.FE.MixedManna.KroneckerProfileWords
