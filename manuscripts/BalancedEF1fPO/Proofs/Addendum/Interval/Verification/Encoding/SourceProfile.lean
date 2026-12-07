import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.StandardForm.IntegralSourceFields
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput

/-! The raw rectangular valuation table and both dimensions on the original public interval input. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SourceProfile
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open Lax109476Proofs.WordDecoding Lax109476.RationalEncoding
abbrev W := List Bool
noncomputable def raw := SpernerPublicValuationRowsFP.run ∘ InputReader.initial
def input {n m : ℕ} (hn:0<n) (v : Fin n→Fin m→ℚ) : DivisibleUniformRuntime.Input := ⟨n,hn,⟨m,v⟩⟩
theorem raw_fp : raw∈FP := by
  have h : InputReader.initial∈FP:=take_mem_FP id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.length SpernerPublicInputValidation.finalSuffix_mem_FP))
  exact mem_FP_comp h SpernerPublicValuationRowsFP.run_mem_FP
theorem raw_exact {n m : ℕ} (hn:0<n) (v : Fin n→Fin m→ℚ) (lo hi:ℚ) :
    raw (inputBits v lo hi)=ComparisonRawInput.raw (input hn v) := by
  let a:SpernerPublicAllocationRelation.Instance:=⟨n,m,hn,v⟩
  rw [raw,Function.comp_apply,(InputSyntax.normalized hn v lo hi).1]
  exact SpernerPublicValuationRowsFP.run_on_source a
theorem m_exact {n m : ℕ} (hn:0<n) (v : Fin n→Fin m→ℚ) (lo hi:ℚ) : IntegralSourceFields.items (inputBits v lo hi)=m := by
  let xs:=[n,m]++encodeRows v++encodeRational lo++encodeRational hi
  have out : InputReader.read (inputBits v lo hi)=block xs:=InputReader.read_input hn v lo hi
  have ht : n*m≤xs.length := by
    simp only [xs,List.length_append,encodeRows_length,Nat.mul_assoc]; omega
  have hb : m≤(block xs).length:=by
    have bw:=Lax109476Proofs.WordSolverSize.length_le_bitSize xs
    rw [block,BooleanWordCodecsTM2.encodeSymbols_length]
    change m≤2*Lax759944.BinaryWordEncoding.bitSize xs
    have := Nat.le_mul_of_pos_left m hn; omega
  rw [IntegralSourceFields.items,out]
  exact BoundedLaxFieldsFP.get_agrees 1 xs hb
end FairDivision.FE.MixedManna.Interval.SourceProfile
