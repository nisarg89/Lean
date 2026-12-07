import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP
import ArithmeticPrograms.Rational.RationalWordOpsFP

/-! Encode a natural number as a reduced rational word. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.FoldedWordLinear

open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP

abbrev W := List Bool

def natRat (x : ℕ) : W := BoundedLaxFieldsFP.field 0 ++ BoundedLaxFieldsFP.field x ++ BoundedLaxFieldsFP.field 1

theorem nat_word (q : ℕ) : natRat q=rat (q:ℚ) := by
  have hn : ¬ (q : ℤ)<0 := by omega
  simp [hn,natRat,BoundedLaxFieldsFP.field,rat,block,Lax109476.RationalEncoding.encodeRational,
    BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]
theorem nat_fp {q : W → ℕ} (h : UnaryFn q) : (fun z => natRat (q z))∈FP :=
  Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP _) (BoundedLaxFieldsFP.field_fp h)) (constFn_mem_FP _)

end FairDivision.FE.MixedManna.FoldedWordLinear
