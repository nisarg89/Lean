import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Divisible.DivisibleUniformRuntimeData
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Divisible.DivisibleFixedAgentSeedMagnitude
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordLinear
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedDyadicParameters
import Lax109476Proofs.WordSolverSize

/-! Physical header, valuation and dyadic radius readers for the manuscript's original fractional input. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ComparisonRawInput
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization RationalWordOpsFP BoundedLaxFieldsFP
open Lax109476Proofs.WordDecoding Lax109476.RationalEncoding Lax759944.BinaryWordEncoding BooleanWordCodecsTM2
open DivisibleUniformRuntime
abbrev W := List Bool
def raw (a : Input) := block (words a)
def V (a : Input) := 2^(raw a).length
def R (a : Input) : ℚ := ((2^((raw a).length+1):ℕ):ℚ)
def radiusWord (q : W) := field 0 ++ FoldedDyadicParameters.powerField (q.length+1) ++ field 1
def extend (a : Input) (i g : ℕ) := if hi : i<a.n then if hg : g<a.table.m then a.table.values ⟨i,hi⟩ ⟨g,hg⟩ else 0 else 0
noncomputable def entry (q : W → W) (i g : W → ℕ) (z : W) :=
  if i z<get 0 (q z) then (if g z<get 1 (q z) then RationalWordInputsFP.readAt
    (fun u=>2+3*(get 1 (q u)*i u+g u)) q z else rat 0) else rat 0
theorem dims (a : Input) (hm : 0<a.table.m) : get 0 (raw a)=a.n ∧ get 1 (raw a)=a.table.m := by
  have hn := Nat.le_mul_of_pos_right a.n hm
  have ht := Nat.le_mul_of_pos_left a.table.m a.positive
  have hnm : a.n*a.table.m ≤ (words a).length := by
    simp only [words,DivisibleFixedAgentSeedTM2.words,List.length_cons,encodeRows_length,Nat.mul_assoc]
    omega
  have hlen := Lax109476Proofs.WordSolverSize.length_le_bitSize (words a)
  have bound : a.n*a.table.m ≤ (raw a).length := by
    rw [raw,block,encodeSymbols_length]
    change a.n*a.table.m≤2*bitSize (words a)
    omega
  have zn : (words a).getD 0 0=a.n := rfl
  have zm : (words a).getD 1 0=a.table.m := rfl
  exact ⟨(get_agrees 0 _ (zn ▸ hn.trans bound)).trans zn,(get_agrees 1 _ (zm ▸ ht.trans bound)).trans zm⟩
theorem radius_fp : radiusWord∈FP := by
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP _) (FoldedDyadicParameters.powerField_fp ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)))) (constFn_mem_FP _)
theorem radius_exact (a : Input) : radiusWord (raw a)=rat (R a) := by
  rw [radiusWord,FoldedDyadicParameters.powerField_exact]
  exact FoldedWordLinear.nat_word _
theorem entry_fp {q : W → W} {i g : W → ℕ} (hq : q∈FP) (hi : UnaryFn i) (hg : UnaryFn g) : entry q i g∈FP := by
  have hn := (get_unary 0).comp hq
  have hm := (get_unary 1).comp hq
  exact (FPPred.lt hi hn).ite_mem_FP ((FPPred.lt hg hm).ite_mem_FP
    (RationalWordInputsFP.readAt_fp ((UnaryFn.const 2).add ((UnaryFn.const 3).mul ((hm.mul hi).add hg))) hq)
    (constFn_mem_FP _)) (constFn_mem_FP _)
theorem entry_exact (a : Input) (hm : 0<a.table.m) (q : W → W) (i g : W → ℕ) (z : W) (hw : q z=raw a) :
    entry q i g z=rat (extend a (i z) (g z)) := by
  have hd := dims a hm
  unfold entry extend
  rw [hw,hd.1,hd.2]
  split_ifs with hi hg
  · let u : Fin a.n := ⟨i z,hi⟩
    let v : Fin a.table.m := ⟨g z,hg⟩
    refine RationalWordInputsFP.readAt_agrees z (words a) (a.table.values u v) (2+3*(a.table.m*(i z)+g z)) hw (by rw [hw,hd.2]) ?_ ?_
    · have h := (finProdFinEquiv (u,v)).isLt
      change g z+a.table.m*i z<a.n*a.table.m at h
      simp only [words,DivisibleFixedAgentSeedTM2.words,List.length_cons,encodeRows_length,Nat.mul_assoc]
      omega
    · rw [Nat.add_comm 2]
      simpa only [words,DivisibleFixedAgentSeedTM2.words,List.drop_succ_cons,List.drop_zero] using FixedBlockWordSlices.rows_slice a.table.values u v
  all_goals rfl
theorem radius_bounds (a : Input) : (∀i g, |(a.table.values i g:ℝ)|≤(V a:ℝ)) ∧ (R a:ℝ)=2*(V a:ℝ) := by
  have hlen : bitSize (words a) ≤ (raw a).length := by
    rw [raw,block,encodeSymbols_length]; change bitSize _≤2*bitSize _; omega
  have each (i : Fin a.n) (g : Fin a.table.m) : (a.table.values i g).num.natAbs ≤ V a := by
    have mem : (a.table.values i g).num.natAbs ∈ words a := by
      change _ ∈ a.n::a.table.m::encodeRows a.table.values
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
      rw [encodeRows,List.mem_flatten]
      refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
      rw [encodeVector,List.mem_flatMap]
      refine ⟨_,List.mem_ofFn.mpr ⟨g,rfl⟩,?_⟩
      simp [encodeRational]
    have h := Lax109476Proofs.WordSolverSize.member_size_le mem
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (h.trans hlen))
  have fold (xs : List ℕ) (h : ∀k∈xs,k≤V a) (k : ℕ) (hk : k≤V a) : xs.foldl max k≤V a := by
    induction xs generalizing k with
    | nil => exact hk
    | cons x xs ih => exact ih (fun l hl=>h l (.tail _ hl)) _ (max_le hk (h x (.head _)))
  have mag : DivisibleFixedAgentSeedTM2.magnitude a.table≤V a := by
    refine fold _ ?_ _ (Nat.one_le_pow _ _ (by decide))
    intro k hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    apply each
  exact ⟨fun i g=>(DivisibleFixedAgentSeedTM2.abs_le_magnitude a.table i g).trans (by exact_mod_cast mag),
    by simp [R,V,pow_succ,mul_comm]⟩
end FairDivision.FE.MixedManna.ComparisonRawInput
