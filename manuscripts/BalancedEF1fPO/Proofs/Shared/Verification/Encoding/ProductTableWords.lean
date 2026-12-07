import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductIntegerTable
import ArithmeticPrograms.Rational.RationalWordFoldFP
import ArithmeticPrograms.Rational.RationalWordFieldFP
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP
import Lax109476Proofs.RamReadMatrix

/-! Clear every valuation by the product of the input denominators, in arbitrary positive dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace FairDivision.FE.MixedManna.Interval.ProductTableWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP UniformLaxProgramFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
abbrev W := List Bool
def idx (u : W) := (pairSnd u).length
noncomputable def count (u : W) := get 0 u*get 1 u
noncomputable def m (u : W) := get 1 (pairFst u)
noncomputable def entry := ComparisonRawInput.entry pairFst (fun u=>idx u/m u) (fun u=>idx u%m u)
noncomputable def common := RationalWordFoldFP.fold true count (RationalWordFieldFP.denominator ∘ entry)
noncomputable def cell (u : W) := run .mul (common (pairFst u)) (entry u)
noncomputable def output (u : W) := field (get 0 u) ++ field (get 1 u) ++ emit count cell u
def scaled (a : DivisibleUniformRuntime.Input) : DivisibleUniformRuntime.Input :=
  ⟨a.n,a.positive,⟨a.table.m,fixedAgentProductScaledValues a.table.values⟩⟩
theorem physical : common∈FP ∧ output∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have ix : UnaryFn idx:=UnaryFn.index
  have m' : UnaryFn m:=(get_unary 1).comp f
  have k : UnaryFn count:=(get_unary 0).mul (get_unary 1)
  have e : entry∈FP:=ComparisonRawInput.entry_fp f (ix.div m') (ix.mod m')
  have d : common∈FP:=RationalWordFoldFP.fold_fp true k (mem_FP_comp e RationalWordFieldFP.physical.2)
  exact ⟨d,Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (field_fp (get_unary 0)) (field_fp (get_unary 1)))
    (emit_fp k (run_mem_FP .mul (mem_FP_comp (g:=common) f d) e))⟩
theorem correct (a : DivisibleUniformRuntime.Input) (hm : 0<a.table.m) :
    common (ComparisonRawInput.raw a)=rat (fixedAgentProductDenominator a.table.values) ∧
    output (ComparisonRawInput.raw a)=ComparisonRawInput.raw (scaled a) := by
  let q:=ComparisonRawInput.raw a
  let v:=a.table.values
  let K:=a.n*a.table.m
  let vec (t : Fin K):=v (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have dims:=ComparisonRawInput.dims a hm
  have cnt : count q=K:=by simp only [q,count,dims,K]
  have ev (t : Fin K) : entry (child q t)=rat (vec t) := by
    obtain ⟨⟨i,g⟩,rfl⟩:=finProdFinEquiv.surjective t
    let u:=child q (finProdFinEquiv (i,g))
    have eu : m u=a.table.m:=by simp [m,u,child,q,dims]
    have ii : idx u/m u=i.val := by
      rw [eu]; simp [idx,u,child,finProdFinEquiv_apply_val,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt g.isLt]
    have gg : idx u%m u=g.val := by
      rw [eu]; simp [idx,u,child,finProdFinEquiv_apply_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]
    have eq:=ComparisonRawInput.entry_exact a hm pairFst (fun x=>idx x/m x) (fun x=>idx x%m x) u (by simp [u,child,q])
    simp only [ii,gg] at eq
    simpa only [entry,u,vec,v,Equiv.symm_apply_apply,ComparisonRawInput.extend,dif_pos i.isLt,dif_pos g.isLt] using eq
  let den (i : ℕ) : ℚ:=if h:i<K then (vec ⟨i,h⟩).den else 0
  have de (t : ℕ) (h:t<count q) : (RationalWordFieldFP.denominator ∘ entry) (child q t)=rat (den t) := by
    rw [cnt] at h
    simp only [Function.comp_apply,ev ⟨t,h⟩,RationalWordFieldFP.denominator_exact,den,dif_pos h]
  have cp:=RationalWordFoldFP.fold_exact true q den de
  have cd : common q=rat (fixedAgentProductDenominator v) := by
    rw [show common q=_ from cp,cnt,←Fin.prod_univ_eq_prod_range]
    congr 1
    simp only [ite_true,den,dif_pos (Fin.isLt _),←Nat.cast_prod]
    change ((∏ t : Fin K,(vec t).den:ℕ):ℚ)=_
    rw [←finProdFinEquiv.prod_comp (fun t : Fin K=>(vec t).den)]
    simp only [vec,Equiv.symm_apply_apply,fixedAgentProductDenominator]
  have cc (t : Fin K) : cell (child q t)=rat (fixedAgentProductScaledValues v (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
    simp only [cell,child,pairFst_pair,cd,show entry (pair q (List.replicate t.val true))=_ from ev t,run_rat,Op.eval,vec,fixedAgentProductScaledValues]
  have out:=OptimalPrimalWordFP.emit_vector count cell q _ cnt cc
  refine ⟨cd,?_⟩
  change output q=block ([a.n,a.table.m]++encodeRows (fixedAgentProductScaledValues v))
  rw [output,out,show get 0 q=_ from dims.1,show get 1 q=_ from dims.2,Lax109476Proofs.RamReadMatrix.encodeRows_flat]
  simp [block,field,chunk,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append,List.append_assoc]
  rfl
end FairDivision.FE.MixedManna.Interval.ProductTableWords
