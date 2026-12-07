import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.InputSyntax
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SignedCapacityTest

/-! Check the integer-quota promise and its exact two bounds on the original interval encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FairDivision.FE.MixedManna.Interval.IntegralSourceFields
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime BoundedLaxFieldsFP RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding BooleanWordCodecsTM2 Lax759944.BinaryWordEncoding
abbrev W := List Bool
noncomputable def agents (z : W) := get 0 (InputReader.read z)
noncomputable def items (z : W) := get 1 (InputReader.read z)
noncomputable def offset (z : W) := 2+3*(agents z*items z)
noncomputable def lower := RationalWordInputsFP.readAt offset InputReader.read
noncomputable def upper := RationalWordInputsFP.readAt (fun z => offset z+3) InputReader.read
noncomputable def floorQ (z : W) := items z/agents z
noncomputable def ceilQ (z : W) := floorQ z + if items z%agents z=0 then 0 else 1
noncomputable def integral (z : W) : Prop := readField 2 z=field 1
noncomputable def good (z : W) : Prop :=
  integral (lower z) ∧ integral (upper z) ∧
  SignedCapacityTest.nonnegative (run .sub (FoldedWordLinear.natRat (floorQ z)) (lower z)) ∧
  SignedCapacityTest.nonnegative (run .sub (upper z) (FoldedWordLinear.natRat (ceilQ z)))
noncomputable def valid (z : W) : Prop := InputSyntax.syntaxOK z ∧ good z
private theorem dimFP : UnaryFn agents ∧ UnaryFn items :=
  ⟨(get_unary 0).comp InputReader.read_mem_FP,(get_unary 1).comp InputReader.read_mem_FP⟩

private theorem bounded : UnaryFn floorQ ∧ UnaryFn ceilQ := by
  have n:=dimFP.1
  have m:=dimFP.2
  have f:=m.div n
  exact ⟨f,f.add (UnaryFn.ite (FPPred.eq (m.mod n) (UnaryFn.const 0)) (UnaryFn.const 0) (UnaryFn.const 1))⟩

theorem fields_fp : lower∈FP ∧ upper∈FP := by
  have o:=(UnaryFn.const 2).add ((UnaryFn.const 3).mul (dimFP.1.mul dimFP.2))
  exact ⟨RationalWordInputsFP.readAt_fp o InputReader.read_mem_FP,
    RationalWordInputsFP.readAt_fp (o.add (UnaryFn.const 3)) InputReader.read_mem_FP⟩
theorem fields_exact {n m : ℕ} (hn : 0<n) (v : Fin n → Fin m → ℚ) (lo hi : ℚ) :
    let z:=inputBits v lo hi
    lower z = rat lo ∧ upper z = rat hi ∧ floorQ z=m/n ∧ ceilQ z=upperSize n m := by
  let z:=inputBits v lo hi
  let pre:=[n,m]++encodeRows v
  let xs:=pre++encodeRational lo++encodeRational hi
  have out : InputReader.read z=block xs := InputReader.read_input hn v lo hi
  have len : pre.length=2+3*(n*m) := by simp [pre,encodeRows_length,Nat.mul_assoc]; omega
  have lowLen : (encodeRational lo).length=3 := rfl
  have highLen : (encodeRational hi).length=3 := rfl
  have size : n*m≤(block xs).length := by
    have l:=Lax109476Proofs.WordSolverSize.length_le_bitSize xs
    have e : xs.length=pre.length+6 := by simp [xs,lowLen,highLen]
    unfold block
    rw [BooleanWordCodecsTM2.encodeSymbols_length]; change n*m ≤ 2*Lax759944.BinaryWordEncoding.bitSize xs
    omega
  have it : items z=m := by
    unfold items; rw [out]; exact get_agrees 1 xs ((Nat.le_mul_of_pos_left m hn).trans size)
  have ag (h : 0 < m) : agents z=n := by
    unfold agents; rw [out]; exact get_agrees 0 xs ((Nat.le_mul_of_pos_right n h).trans size)
  have prod : agents z*items z=n*m := by
    rw [it]; by_cases hm : m=0
    · simp [hm]
    · rw [ag (Nat.pos_of_ne_zero hm)]
  have off : offset z=pre.length := by simp [offset,prod,len]
  have lc : lower z=rat lo := by
    apply RationalWordInputsFP.readAt_agrees z xs lo pre.length out off
    · simp [xs,lowLen,highLen]
    · simp only [xs,List.append_assoc,List.drop_left]
      change ((encodeRational lo++encodeRational hi).take (encodeRational lo).length)=_
      exact List.take_left
  have hc : upper z=rat hi := by
    have f : (pre++encodeRational lo).length=pre.length+3 := by simp [lowLen]
    apply RationalWordInputsFP.readAt_agrees z xs hi (pre++encodeRational lo).length out
      (by simp [off,f])
    · simp [xs,lowLen,highLen]
    · simp only [xs,List.drop_left]
      simpa only [highLen] using List.take_length (l:=encodeRational hi)
  change lower z=rat lo ∧ upper z=rat hi ∧ floorQ z=m/n ∧ ceilQ z=upperSize n m
  refine ⟨lc,hc,?_,?_⟩ <;>
    by_cases hm : m=0
  · simp [floorQ,it,hm]
  · simp [floorQ,it,ag (Nat.pos_of_ne_zero hm)]
  · simp [ceilQ,floorQ,it,hm,upperSize]
  · simp [ceilQ,floorQ,it,ag (Nat.pos_of_ne_zero hm),upperSize]
private theorem integral_eq (q : ℚ) : integral (rat q) ↔ q.den=1 := by
  let xs:=encodeRational q
  have hr : readField 2 (rat q) = field q.den := by
    simpa [xs,readField,rat,block,field,NaturalWordFrame.output,NaturalWordFrame.Piece.output,
      NaturalWordFrame.Expr.eval,encodeRational] using NaturalWordFrame.source_on_words [.emitWord (.cell 2)] xs
      (by simp [NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid])
  unfold integral; rw [hr]
  refine ⟨fun he => ?_, fun h => congrArg field h⟩
  have eq := congrArg decodeSymbols he
  simp only [field,decodeSymbols_encode] at eq
  let bit (s : Symbol) : Bool := s == Symbol.one
  have hbit (b : Bool) : bit (if b then Symbol.one else Symbol.zero) = b := by cases b <;> decide
  have rel := congrArg (fun w : List Symbol => w.tail.map bit) eq
  simp only [encode,encodeNat,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.tail_cons,
    List.map_map,Function.comp_def,hbit,List.map_id_fun] at rel
  simpa [Nat.fromBitsLE_bits,show Nat.fromBitsLE [true]=1 by decide] using congrArg Nat.fromBitsLE rel

private theorem good_iff {n m : ℕ} (hn : 0<n) (v : Fin n → Fin m → ℚ) (lo hi : ℚ) :
    good (inputBits v lo hi) ↔ lo.den=1 ∧ hi.den=1 ∧ lo≤(m/n:ℕ) ∧ (upperSize n m:ℚ)≤hi := by
  obtain ⟨l,h,f,c⟩:=fields_exact hn v lo hi
  simp only [good,l,h,f,c,integral_eq,FoldedWordLinear.nat_word,run_rat,Op.eval,SignedCapacityTest.nonnegative_rat,sub_nonneg]

theorem valid_pred (h : FPPred (fun z => (SpernerPublicAllocationRelation.decode z).isSome)) :
    FPPred valid := by
  have den : FPPred integral := FPWordPredicates.wordEq (NaturalWordFrame.source_mem_FP [.emitWord (.cell 2)]) (constFn_mem_FP _)
  have pos {f : W → W} (hf : f∈FP) : FPPred (fun z => SignedCapacityTest.nonnegative (f z)) :=
    FPWordPredicates.wordEq (mem_FP_comp hf (NaturalWordFrame.source_mem_FP [.emitWord (.cell 0)])) (constFn_mem_FP _)
  have g : FPPred good := (den.comp fields_fp.1).and ((den.comp fields_fp.2).and
    ((pos (run_mem_FP .sub (FoldedWordLinear.nat_fp bounded.1) fields_fp.1)).and
     (pos (run_mem_FP .sub fields_fp.2 (FoldedWordLinear.nat_fp bounded.2)))))
  exact (InputSyntax.syntax_pred h).and g
theorem valid_iff (z : W) : valid z ↔ ∃ I : IntegralInput, z=I.word := by
  constructor
  · rintro ⟨syntaxOK,hg⟩
    obtain ⟨a,lo,hi,rfl⟩ := (InputSyntax.syntax_iff _).mp syntaxOK
    obtain ⟨ld,hd,l,h⟩ := (good_iff a.positive a.values lo hi).mp hg
    have el:= (Rat.den_eq_one_iff lo).mp ld
    have eh:= (Rat.den_eq_one_iff hi).mp hd
    have ha : Admissible a.n a.m lo.num hi.num := by
      rw [←el] at l; rw [←eh] at h
      constructor
      · apply (Int.cast_le (R:=ℚ)).mp
        simpa only [Int.cast_natCast] using l
      · apply (Int.cast_le (R:=ℚ)).mp
        simpa only [Int.cast_natCast] using h
    refine ⟨⟨a.n,a.m,a.positive,a.values,lo.num,hi.num,ha⟩,?_⟩
    simp only [IntegralInput.word,el,eh]
  · rintro ⟨I,rfl⟩
    refine ⟨(InputSyntax.syntax_iff _).mpr ⟨⟨I.n,I.m,I.positive,I.values⟩,(I.lo:ℚ),(I.hi:ℚ),rfl⟩,?_⟩
    exact (good_iff I.positive I.values I.lo I.hi).mpr ⟨Rat.den_intCast _,Rat.den_intCast _,
      by simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℚ)).mpr I.admissible.1,
      by simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℚ)).mpr I.admissible.2⟩
end FairDivision.FE.MixedManna.Interval.IntegralSourceFields
