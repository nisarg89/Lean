import ArithmeticPrograms.Rational.RationalWordInputsFP
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices

/-! Uniform projections from the folded LP's normalized binary query, including its two rational arrays. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.FoldedNativeInput
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
abbrev W := List Bool
def source {n m : ℕ} (k : ℕ) (M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) : W :=
  pair (List.replicate n true) (pair (List.replicate m true) (pair (List.replicate k true)
    (pair (pair (rat M) (rat lam)) (pair (block (encodeVector w)) (block (encodeRows v))))))

def tail (z : W) := pairSnd z
def agents (z : W) := (pairFst z).length
def items (z : W) := agents (tail z)
def depth (z : W) := items (tail z)
def payload (z : W) := tail (tail (tail z))
def radius (z : W) := pairFst (pairFst (payload z))
def penalty (z : W) := pairSnd (pairFst (payload z))
def weights (z : W) := pairFst (pairSnd (payload z))
def values (z : W) := pairSnd (pairSnd (payload z))

theorem dimensions : UnaryFn agents ∧ UnaryFn items ∧ UnaryFn depth  := by
  have ha : UnaryFn agents := UnaryFn.length Cobham.fstBlock_mem_FP
  exact ⟨ha,ha.comp Cobham.sndBlock_mem_FP,(ha.comp Cobham.sndBlock_mem_FP).comp Cobham.sndBlock_mem_FP⟩
theorem coordinates : radius∈FP ∧ penalty∈FP ∧ weights∈FP ∧ values∈FP  := by
  have hp : payload∈FP := mem_FP_comp (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.sndBlock_mem_FP) Cobham.sndBlock_mem_FP
  have pair1 := mem_FP_comp hp Cobham.fstBlock_mem_FP
  have pair2 := mem_FP_comp hp Cobham.sndBlock_mem_FP
  exact ⟨mem_FP_comp pair1 Cobham.fstBlock_mem_FP,mem_FP_comp pair1 Cobham.sndBlock_mem_FP,
    mem_FP_comp pair2 Cobham.fstBlock_mem_FP,mem_FP_comp pair2 Cobham.sndBlock_mem_FP⟩

noncomputable def wAt (original : W → W) (i : W → ℕ) : W → W :=
  RationalWordInputsFP.readAt (fun z => 3*i z) (fun z => weights (original z))
noncomputable def vAt (original : W → W) (i g : W → ℕ) : W → W :=
  RationalWordInputsFP.readAt (fun z => 3*(items (original z)*i z+g z)) (fun z => values (original z))

theorem w_fp {original : W → W} {i : W → ℕ} (ho : original∈FP) (hi : UnaryFn i) : wAt original i∈FP  := RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul hi) (mem_FP_comp (g:=weights) ho coordinates.2.2.1)
theorem v_fp {original : W → W} {i g : W → ℕ} (ho : original∈FP) (hi : UnaryFn i) (hg : UnaryFn g) :
    vAt original i g∈FP  := RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul ((((dimensions.2.1.comp ho).mul hi).add hg))) (mem_FP_comp (g:=values) ho coordinates.2.2.2)
theorem w_correct {n m : ℕ} (k : ℕ) (M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ)
    (original : W → W) (index : W → ℕ) (z : W) (i : Fin n)
    (ho : original z=source k M lam w v) (hi : index z=i.val) :
    wAt original index z=rat (w i)  := by
  refine RationalWordInputsFP.readAt_agrees z (encodeVector w) (w i) (3*i.val) ?_ ?_ ?_
    (FixedBlockWordSlices.vector_slice w i)
  · simp [ho,source,weights,payload,tail]
  · rw [hi]
  · rw [encodeVector_length]
    omega
theorem v_correct {n m : ℕ} (k : ℕ) (M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ)
    (original : W → W) (first second : W → ℕ) (z : W) (i : Fin n) (g : Fin m)
    (ho : original z=source k M lam w v) (hi : first z=i.val) (hg : second z=g.val) :
    vAt original first second z=rat (v i g)  := by
  refine RationalWordInputsFP.readAt_agrees z (encodeRows v) (v i g) (3*(m*i.val+g.val)) ?_ ?_ ?_
    (FixedBlockWordSlices.rows_slice v i g)
  · simp [ho,source,values,payload,tail]
  · simp [ho,source,items,agents,tail,hi,hg]
  · rw [encodeRows_length,Nat.mul_assoc]
    have h := (finProdFinEquiv (i,g)).isLt
    change g.val+m*i.val<n*m at h
    omega
end FairDivision.FE.MixedManna.FoldedNativeInput
