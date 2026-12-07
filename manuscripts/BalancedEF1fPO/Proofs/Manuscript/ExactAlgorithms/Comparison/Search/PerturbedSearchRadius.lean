import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.OrdinaryPerturbationData
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput

/-! The binary perturbation's first denominator pays for the potential box of the original welfare witness. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.PerturbedSearchRadius
open FairDivision.Optimization RationalWordOpsFP OrdinaryProductWords OrdinaryPerturbationData Lax759944.BinaryWordEncoding
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
def instanceOf (a : OrdinaryPerturbationData.Input) : DivisibleUniformRuntime.Input := ⟨a.n,a.positive,⟨a.m,perturbed a⟩⟩
theorem radius_bound (a : OrdinaryPerturbationData.Input) :
    2*((rationalTableValueBound (scaled a)+1:ℕ):ℝ)≤(ComparisonRawInput.R (instanceOf a):ℝ) := by
  let I := instanceOf a
  let i : Fin a.n := ⟨0,a.positive⟩
  let g : Fin a.m := ⟨0,a.positive.trans_le a.enough⟩
  let q := 4^(CoarseDyadicPerturbation.precision (s a))
  have qpos : 0<q := by dsimp [q]; positivity
  have val : (perturbed a i g).den=q := by
    unfold perturbed KroneckerPerturbation.values
    rw [Rat.intCast_add_den]
    simp only [RowKroneckerCode.exponent,i,g,Nat.zero_add,pow_zero,Nat.mul_one,pow_one,one_div]
    exact Rat.inv_natCast_den_of_pos qpos
  have mem : (perturbed a i g).den ∈ DivisibleUniformRuntime.words I := by
    change _∈a.n::a.m::encodeRows (perturbed a)
    apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
    rw [encodeRows,List.mem_flatten]
    refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    rw [encodeVector,List.mem_flatMap]
    refine ⟨_,List.mem_ofFn.mpr ⟨g,rfl⟩,?_⟩
    simp [encodeRational]
  rw [val] at mem
  have qsize : s a≤q.size := by
    change _≤(4^(CoarseDyadicPerturbation.precision (s a))).size
    rw [show 4=2^2 by decide,←Nat.pow_mul,Nat.size_pow]
    unfold CoarseDyadicPerturbation.precision
    omega
  have width (xs : List ℕ) : bitSize xs≤(block xs).length := by
    rw [block,BooleanWordCodecsTM2.encodeSymbols_length]; change bitSize xs≤2*bitSize xs; omega
  have meas := qsize.trans ((Lax109476Proofs.WordSolverSize.member_size_le mem).trans (width _))
  let V := rationalTableValueBound (scaled a)
  have vs := fixedAgentProductValueBound_bits_le_inputBits a.values
  have params := UniformProductPreprocessorTM2.parameters a
  have iv : rationalTableInputBits a.values≤bitSize (UniformProductPreprocessorRAM.inputWords a) := params.2.2.2
  have sv : V.size ≤ s a := by
    change (rationalTableValueBound (fixedAgentProductScaledValues a.values)).size≤2+2*(block (UniformProductPreprocessorRAM.inputWords a)).length+_
    have hw:=width (UniformProductPreprocessorRAM.inputWords a)
    omega
  have sv' : V.size≤(ComparisonRawInput.raw I).length := sv.trans meas
  have h : V+1≤ComparisonRawInput.V I := (Nat.lt_size_self V).trans_le (Nat.pow_le_pow_right (by decide : 1≤2) sv')
  rw [(ComparisonRawInput.radius_bounds I).2]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
end FairDivision.FE.MixedManna.PerturbedSearchRadius
