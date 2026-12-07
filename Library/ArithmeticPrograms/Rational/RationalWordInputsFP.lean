import ArithmeticPrograms.Rational.RationalWordOpsFP
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP
import Mathlib.Data.Rat.Lemmas

/-! Rational input fields and exactly spelled dyadic coefficients for polynomial-size LPs. -/
set_option autoImplicit false
namespace FairDivision.Optimization.RationalWordInputsFP
open Complexity Complexity.Tactic.PolyTime BooleanWordCodecsTM2 BoundedLaxFieldsFP
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding RationalWordOpsFP
abbrev W := List Bool
def slicePlan : NaturalWordFrame.Plan := [.emitSlice (.add (.cell 0) (.literal 1)) (.literal 3)]
noncomputable def readAt (offset : W → ℕ) (data : W → W) (z : W) :=
  NaturalWordFrame.source slicePlan (field (offset z) ++ data z)
noncomputable def read (offset : W → ℕ) := readAt offset id
def dyadic (j : ℕ) : W := block [0,1] ++ [false,false] ++
  (List.replicate (2*j) [false,true]).flatten ++ [true,false]

theorem readAt_fp {off : W → ℕ} {data : W → W} (h : UnaryFn off) (hd : data ∈ FP) :
    readAt off data ∈ FP  := mem_FP_comp (Cobham.appendFn_mem_FP (field_fp h) hd) (NaturalWordFrame.source_mem_FP _)

theorem readAt_agrees {off : W → ℕ} {data : W → W} (z : W) (xs : List ℕ) (q : ℚ) (i : ℕ)
    (hxs : data z=block xs) (hoff : off z=i) (hlen : i+3 ≤ xs.length)
    (hr : (xs.drop i).take 3 = encodeRational q) : readAt off data z=rat q  := by
  have dat : field (off z) ++ data z=block (i::xs) := by
    simp [hoff,hxs,field,block,encodeSymbols,encode,List.flatMap_append]
  have hv : NaturalWordFrame.Valid (i::xs) slicePlan := by
    simp [NaturalWordFrame.Valid,slicePlan,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval]
    omega
  rw [readAt,dat]
  have h := NaturalWordFrame.source_on_words slicePlan (i::xs) hv
  simpa [rat,block,slicePlan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,
    NaturalWordFrame.Expr.eval, hr] using h

theorem read_fp {off : W → ℕ} (h : UnaryFn off) : read off ∈ FP  := readAt_fp h id_mem_FP

theorem read_agrees (off : W → ℕ) (xs : List ℕ) (q : ℚ) (i : ℕ)
    (hoff : off (block xs)=i) (hlen : i+3 ≤ xs.length)
    (hr : (xs.drop i).take 3 = encodeRational q) : read off (block xs)=rat q  := readAt_agrees _ xs q i rfl hoff hlen hr

theorem dyadic_fp {j : W → ℕ} (h : UnaryFn j) : (fun z => dyadic (j z)) ∈ FP  := by
  have hzeros := flatMap_range_mem_FP (constFn_mem_FP [false,true])
    (((UnaryFn.const 2).mul h).mem_FP)
  have eq (n : ℕ) : (List.range n).flatMap (fun _ => [false,true]) =
      (List.replicate n [false,true]).flatten := by simp [List.flatMap_def]
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (constFn_mem_FP (block [0,1] ++ [false,false])) hzeros) (constFn_mem_FP [true,false]))
  intro z
  simp [dyadic,eq]

theorem dyadic_rat (j : ℕ) : dyadic j = rat ((1/4 : ℚ)^j)  := by
  let D := (2:ℕ)^(2*j)
  have hd : 0<D := pow_pos (by decide) _
  have hq : (1/4:ℚ)^j = (D:ℚ)⁻¹ := by
    dsimp [D]
    push_cast
    rw [pow_mul]
    rw [one_div,inv_pow]
    norm_num
  have hnum : ((D:ℚ)⁻¹).num = 1 := by
    rw [Rat.inv_natCast_num,Int.sign_eq_one_iff_pos]
    exact_mod_cast hd
  have code : encodeRational ((1/4:ℚ)^j)=[0,1,D] := by
    rw [hq]
    unfold encodeRational
    rw [hnum, Rat.inv_natCast_den_of_pos hd]
    norm_num
  have digits (k : ℕ) : (2^k).bits = List.replicate k false ++ [true] := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ,Nat.mul_comm,Nat.bit0_bits _ (by positivity),ih,List.replicate_succ]; rfl
  unfold rat
  rw [code]
  simp [dyadic,block,encodeSymbols,encode,encodeNat,D,digits,List.map_append,
    List.flatMap_append,List.flatMap_def,symbolBits,List.append_assoc]

end FairDivision.Optimization.RationalWordInputsFP
