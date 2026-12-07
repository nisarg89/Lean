import ArithmeticPrograms.Rational.RationalWordFoldFP
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordLinear
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.Precision
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The exact factorial and power in the interval Pareto-gap parameter. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ParameterInputs
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
abbrev W := List Bool
inductive Param | n | m | h | v | gap deriving DecidableEq
def source (n m H V : ℕ) := pair (pair (List.replicate n true) (List.replicate m true)) (pair (List.replicate H true) (rat V))
def n (z : W) := (pairFst (pairFst z)).length
def m (z : W) := (pairSnd (pairFst z)).length
def h (z : W) := (pairFst (pairSnd z)).length
def v (z : W) := pairSnd (pairSnd z)
def next (z : W) := FoldedWordLinear.natRat ((pairSnd z).length+1)
noncomputable def base (z : W) := run .add (run .mul (FoldedWordLinear.natRat (m z)) (v z)) (rat 1)
noncomputable def gap (z : W) := run .mul
  (RationalWordFoldFP.fold true (fun u=>n u+1) next z)
  (RationalWordFoldFP.fold true (fun u=>n u+1) (base ∘ pairFst) z)
noncomputable def field : Param → W → W
  | .n=>FoldedWordLinear.natRat ∘ n | .m=>FoldedWordLinear.natRat ∘ m | .h=>FoldedWordLinear.natRat ∘ h
  | .v=>v | .gap=>gap
def value (n m H V : ℕ) : Param → ℚ | .n=>n | .m=>m | .h=>H | .v=>V | .gap=>paretoDen n m V
theorem field_fp (k : Param) : field k∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have s:=Cobham.sndBlock_mem_FP
  have hn : UnaryFn n:=UnaryFn.length (mem_FP_comp f f)
  have hm : UnaryFn m:=UnaryFn.length (mem_FP_comp f s)
  have hh : UnaryFn h:=UnaryFn.length (mem_FP_comp s f)
  have hv : v∈FP:=mem_FP_comp s s
  have base_fp : base∈FP:=run_mem_FP .add (run_mem_FP .mul (FoldedWordLinear.nat_fp hm) hv) (constFn_mem_FP _)
  cases k with
  | n=>exact FoldedWordLinear.nat_fp hn
  | m=>exact FoldedWordLinear.nat_fp hm
  | h=>exact FoldedWordLinear.nat_fp hh
  | v=>exact hv
  | gap=>
    exact run_mem_FP .mul (RationalWordFoldFP.fold_fp true (hn.add (UnaryFn.const 1)) (FoldedWordLinear.nat_fp (UnaryFn.index.add (UnaryFn.const 1))))
      (RationalWordFoldFP.fold_fp true (hn.add (UnaryFn.const 1)) (mem_FP_comp (g:=base) f base_fp))
theorem field_exact (N M H V : ℕ) (k : Param) : field k (source N M H V)=rat (value N M H V k) := by
  let z:=source N M H V
  have hn : n z=N := by simp [n,z,source]
  have hm : m z=M := by simp [m,z,source]
  have hh : h z=H := by simp [h,z,source]
  have hv : v z=rat V := by simp [v,z,source]
  have hc (i : ℕ) : next (child z i)=rat ((i+1:ℕ):ℚ) := by simp [next,child,FoldedWordLinear.nat_word]
  have hb (i : ℕ) : (base ∘ pairFst) (child z i)=rat ((M*V+1:ℕ):ℚ) := by
    simp only [Function.comp_apply,child,pairFst_pair,base,hm,hv,FoldedWordLinear.nat_word,run_rat,Op.eval]; norm_cast
  change field k z=_
  cases k with
  | n=>simp [field,hn,FoldedWordLinear.nat_word,value]
  | m=>simp [field,hm,FoldedWordLinear.nat_word,value]
  | h=>simp [field,hh,FoldedWordLinear.nat_word,value]
  | v=>exact hv
  | gap=>
    change gap z=rat _
    rw [gap,RationalWordFoldFP.fold_exact true z (fun i => ((i+1:ℕ):ℚ)) (fun i _=>hc i),
      RationalWordFoldFP.fold_exact true z (fun _ => ((M*V+1:ℕ):ℚ)) (fun i _=>hb i),hn]
    simp only [ite_true,run_rat,Op.eval,value,paretoDen,Finset.prod_const,Finset.card_range,←Nat.cast_prod,Finset.prod_range_add_one_eq_factorial,Nat.cast_mul,Nat.cast_pow]
end FairDivision.FE.MixedManna.Interval.ParameterInputs
