import ArithmeticPrograms.Rational.EncodedNaturalRationalFP
import ArithmeticPrograms.WordPrograms.NaturalWordFrame

/-! Shift one binary natural barycentric coordinate by its two root indicators. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCoordinateShift
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open Lax109476.RationalEncoding
abbrev W := List Bool
def castWord (s : W) := block [0]++s++block [1]
def numerator : NaturalWordFrame.Plan := [.emitWord (.cell 1)]
noncomputable def word (base pos neg : W→W) (z : W) := NaturalWordFrame.source numerator
  (run .sub (run .add (castWord (base z)) (pos z)) (neg z))
theorem word_fp {base pos neg : W→W} (hb : base∈FP) (hp : pos∈FP) (hn : neg∈FP) : word base pos neg∈FP := by
  have cb : (fun z=>castWord (base z))∈FP := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP _) hb) (constFn_mem_FP _)
  exact mem_FP_comp (run_mem_FP .sub (run_mem_FP .add cb hp) hn) (NaturalWordFrame.source_mem_FP numerator)
theorem word_exact {base pos neg : W→W} (z : W) (a b c : ℕ) (h : c≤a+b)
    (ha : base z=block [a]) (hb : pos z=rat (b:ℚ)) (hc : neg z=rat (c:ℚ)) :
    word base pos neg z=block [a+b-c] := by
  have cc : castWord (block [a])=rat (a:ℚ):=FoldedWordLinear.nat_word a
  have norm : (a:ℚ)+b-c=((a+b-c:ℕ):ℚ):=by rw [Nat.cast_sub h,Nat.cast_add]
  simp only [word,ha,hb,hc,cc,run_rat,Op.eval,norm]
  let xs:=encodeRational ((a+b-c:ℕ):ℚ)
  have val : xs.getD 1 0=a+b-c:=by simp [xs,encodeRational]
  have ok : NaturalWordFrame.Valid xs numerator := by simp [numerator,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid]
  have out : NaturalWordFrame.source numerator (block xs)=block (NaturalWordFrame.output numerator xs) := NaturalWordFrame.source_on_words numerator xs ok
  change NaturalWordFrame.source numerator (block xs)=_
  rw [out]
  simp only [numerator,NaturalWordFrame.output,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,val]
end FairDivision.FE.MixedManna.KuhnCoordinateShift
