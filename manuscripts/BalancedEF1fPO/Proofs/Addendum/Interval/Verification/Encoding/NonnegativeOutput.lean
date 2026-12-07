import ArithmeticPrograms.Rational.RationalWordInputsFP
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalTaggedEncodingBridge

/-! Write a nonnegative fractional coordinate in the original signed public rational encoding. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.NonnegativeOutput
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
abbrev W := List Bool
def count (z:W) := (z.length-2)/2
def tags (tag:Bool) (z:W) := (List.range (count z)).flatMap (fun i=>[true,tag,z.getD (2+2*i) false])
noncomputable def output (z:W) :=
  let n:=readField 1 z
  let d:=readField 2 z
  (if n=block [0] then [] else [true,false,false]++tags false n) ++ tags true d ++ [false]
private def digits (xs:W) := xs.flatMap (fun b=>[b,!b])
private theorem raw (n:ℕ) : block [n]=[false,false]++digits n.bits := by
  have bit (b:Bool) : BooleanWordCodecsTM2.symbolBits (if b then Lax759944.BinaryWordEncoding.Symbol.one else .zero)=[b,!b]:=by cases b <;> rfl
  simp [block,digits,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,Lax759944.BinaryWordEncoding.encodeNat,List.flatMap_map,Function.comp_def,bit]
  rfl
private theorem even (xs:W) (i:ℕ) : (digits xs).getD (2*i) false=xs.getD i false:=by
  induction xs generalizing i with
  | nil=>simp [digits]
  | cons b bs ih=>cases i with
    | zero=>rfl
    | succ i=>simp only [digits,List.flatMap_cons,List.cons_append,List.nil_append,Nat.mul_succ,Nat.add_assoc];exact ih i
private theorem width (xs:W) : (digits xs).length=2*xs.length:=by
  induction xs with
  | nil=>rfl
  | cons b bs ih=>change ((digits bs).length+1)+1=2*(bs.length+1); omega
private theorem tag_eq (tag:Bool) (n:ℕ) : tags tag (block [n])=Hardness.RationalTaggedBitLoopRAM.taggedBits tag n.bits:=by
  rw [raw]
  have cnt:count ([false,false]++digits n.bits)=n.bits.length:=by simp [count,width]
  have eq (i:ℕ) : ([false,false]++digits n.bits).getD (2+2*i) false=n.bits.getD i false:=by
    rw [Nat.add_comm 2];exact even _ _
  have map : (List.range n.bits.length).map (fun i=>n.bits.getD i false)=n.bits:=by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact List.getD_eq_getElem _ false hj
  simp only [tags,cnt,eq,Hardness.RationalTaggedBitLoopRAM.taggedBits]
  conv_rhs => rw [←map,List.flatMap_map]
private theorem tags_fp (tag:Bool) : tags tag∈FP:=by
  have k:UnaryFn count:=((UnaryFn.length id_mem_FP).sub (UnaryFn.const 2)).div (UnaryFn.const 2)
  have bit:=FPPred.getBit Cobham.fstBlock_mem_FP ((UnaryFn.const 2).add ((UnaryFn.const 2).mul UnaryFn.index))
  have one:=bit.ite_mem_FP (constFn_mem_FP [true,tag,true]) (constFn_mem_FP [true,tag,false])
  apply mem_FP_of_eq (flatMap_range_mem_FP one k.mem_FP)
  intro z
  simp only [List.length_replicate,tags]
  congr 1
  funext i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  rw [List.getD_eq_getElem?_getD]
  cases z[2+2*i]?.getD false <;> rfl
theorem output_fp : output∈FP := by
  have read (k:ℕ) : readField k∈FP:=NaturalWordFrame.source_mem_FP _
  have n := mem_FP_comp (read 1) (tags_fp false)
  have d := mem_FP_comp (read 2) (tags_fp true)
  have pre := (FPWordPredicates.wordEq (read 1) (constFn_mem_FP (block [0]))).ite_mem_FP (constFn_mem_FP [])
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true,false,false]) n)
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP pre d) (constFn_mem_FP [false])
theorem spells (q:ℚ) (h:0≤q) : output (rat q)=rationalEntryBits q := by
  let xs:=Lax109476.RationalEncoding.encodeRational q
  have field (i:ℕ) : readField i (rat q)=block [xs.getD i 0]:=by
    apply (NaturalWordFrame.source_on_words [.emitWord (.cell i)] xs (by simp [NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid])).trans
    rfl
  have num : readField 1 (rat q)=block [q.num.natAbs]:=field 1
  have den : readField 2 (rat q)=block [q.den]:=field 2
  obtain ⟨a,ha⟩:=Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr h)
  rw [output,num,den,Hardness.rationalEntryBits_eq_tagged,ha,Int.natAbs_natCast,tag_eq true]
  cases a with
  | zero=>simp only [ite_true,if_pos rfl,List.nil_append];rfl
  | succ a=>
    have nz:(block [a+1])≠block [0]:=by
      intro eq
      have len:=congrArg List.length eq
      simp [raw,width] at len
      have := congrArg Nat.fromBitsLE len
      rw [Nat.fromBitsLE_bits] at this
      change a+1=0 at this
      omega
    rw [if_neg nz,tag_eq]
    change _=Hardness.RationalTaggedBitLoopRAM.taggedBits false (2*(a+1)).bits++_++_
    rw [Nat.bit0_bits _ (by omega)]
    rfl
end FairDivision.FE.MixedManna.Interval.NonnegativeOutput
