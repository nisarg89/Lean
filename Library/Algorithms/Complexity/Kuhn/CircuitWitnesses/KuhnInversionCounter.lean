import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! Count the inversions of a queried finite array in binary-polynomial time and identify its orientation. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnInversionCounter
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP
abbrev W := List Bool
def total (d f : W→ℕ) (z : W) := ∑ k ∈ Finset.range (d z),f (child z k)
theorem total_unary {d f : W→ℕ} (hd : UnaryFn d) (hf : UnaryFn f) : UnaryFn (total d f) := by
  let words:=emit d (fun u=>List.replicate (f u) true)
  apply (UnaryFn.length (show words∈FP from emit_fp hd hf.mem_FP)).of_eq
  intro z
  have aux (n : ℕ) : ((List.range n).flatMap (fun k=>List.replicate (f (child z k)) true)).length =
      ∑ k ∈ Finset.range n,f (child z k) := by
    induction n with
    | zero => simp
    | succ k ih => simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_append,List.length_replicate,Finset.sum_range_succ,ih]
  exact aux (d z)
def inversion (f : W→ℕ) (u : W) :=
  if (pairSnd u).length < (pairSnd (pairFst u)).length ∧
      f (pairFst u) ≤ f (pair (pairFst (pairFst u)) (pairSnd u)) then 1 else 0
def count (d f : W→ℕ) := total d (total (fun u=>d (pairFst u)) (inversion f))
theorem count_unary {d f : W→ℕ} (hd : UnaryFn d) (hf : UnaryFn f) : UnaryFn (count d f) := by
  have fst:=Cobham.fstBlock_mem_FP
  have snd:=Cobham.sndBlock_mem_FP
  have p := (FPPred.lt UnaryFn.index (UnaryFn.index.comp fst)).and (FPPred.le (hf.comp fst) (hf.comp (mem_FP_pair (mem_FP_comp fst fst) snd)))
  exact total_unary hd (total_unary (hd.comp fst) (UnaryFn.ite p (UnaryFn.const 1) (UnaryFn.const 0)))
theorem sign {d f : W→ℕ} (z : W) {n : ℕ} (v : Fin n→ℕ) (dim : d z=n)
    (spells : ∀i : Fin n,f (child z i.val)=v i) :
    (-1:ℤ)^(count d f z) = ((∏ j : Fin n,∏ i ∈ Finset.Iio j, if v i<v j then (1:ℤˣ) else -1):ℤ) := by
  have rows (j : Fin n) : total (fun u=>d (pairFst u)) (inversion f) (child z j.val) =
      ∑ i : Fin n,if i<j ∧ v j≤v i then 1 else 0 := by
    simp only [total,child,pairFst_pair,dim]
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inversion,pairSnd_pair,pairFst_pair,List.length_replicate]
    change (if i.val<j.val ∧ f (child z j.val)≤f (child z i.val) then _ else _) = _
    rw [spells,spells];rfl
  have allRows : count d f z=∑ j : Fin n,∑ i : Fin n,if i<j ∧ v j≤v i then 1 else 0 := by
    rw [count,total,dim,←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _=>rows j)
  rw [allRows,←Finset.prod_pow_eq_pow_sum]
  simp only [Units.coe_prod,apply_ite,Units.val_one,Units.coe_neg_one]
  apply Finset.prod_congr rfl
  intro j _
  rw [←Finset.prod_pow_eq_pow_sum]
  have fil : Finset.Iio j=(Finset.univ.filter (fun i=>i<j)) :=by ext i;simp
  rw [fil,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i<j <;> by_cases k : v i<v j <;> simp [h,k,show v j≤v i ↔ ¬v i<v j by omega]
end FairDivision.FE.MixedManna.KuhnInversionCounter
