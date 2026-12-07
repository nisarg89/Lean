import ArithmeticPrograms.WordPrograms.NaturalWordFrameFP
import ArithmeticPrograms.Machines.FPWordPredicates
import Complexitylib.Classes.P.NatCodes
import Complexitylib.Classes.P.Range

/-! Bounded numerical headers of the physical three-symbol LP word, as Cobham functions. -/
set_option autoImplicit false
namespace FairDivision.Optimization.BoundedLaxFieldsFP
open Complexity Complexity.Tactic.PolyTime Lax759944.BinaryWordEncoding BooleanWordCodecsTM2
abbrev Word := List Bool
def field (n : ℕ) : Word := encodeSymbols (encode [n])

theorem field_fp {f : Word → ℕ} (hf : UnaryFn f) : (fun z => field (f z)) ∈ FP := by
  let bits (z : Word) := (f z).bits
  let chunk (b : Bool) : Word := if b then [true,false] else [false,true]
  have hb : bits ∈ FP := Complexity.bits_mem_FP hf
  let rule (u : Word) := chunk ((bits (pairFst u)).getD (pairSnd u).length false)
  have hr : rule ∈ FP := (FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP hb) UnaryFn.index).ite_mem_FP
      (constFn_mem_FP [true,false]) (constFn_mem_FP [false,true])
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP [false,false])
    (flatMap_range_mem_FP hr hb))
  intro z
  have hlist (b : Word) : (List.range b.length).map (fun i => b.getD i false) = b := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact List.getD_eq_getElem b false hj
  have hchunk (b : Bool) : symbolBits (if b then Symbol.one else Symbol.zero)=chunk b := by cases b <;> rfl
  change [false,false] ++ (List.range (bits z).length).flatMap (fun i => rule (pair z (List.replicate i true))) = field (f z)
  simp only [rule,pairFst_pair,pairSnd_pair,List.length_replicate]
  rw [← List.flatMap_map, hlist]
  simp only [field,encode,encodeNat,encodeSymbols,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.flatMap_map,Function.comp_def,hchunk,bits]
  rfl

noncomputable def readField (slot : ℕ) := NaturalWordFrame.source [.emitWord (.cell slot)]

noncomputable def get (slot : ℕ) (z : Word) : ℕ := (List.range (z.length+1)).findIdx
  fun i => decide (readField slot z = field i)

theorem get_unary (slot : ℕ) : UnaryFn (get slot) := by
  let left := NaturalWordFrame.source_mem_FP [.emitWord (.cell slot)]
  have right := field_fp UnaryFn.index
  have cmp := FPWordPredicates.wordEq (mem_FP_comp Cobham.fstBlock_mem_FP left) right
  have h := ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).find cmp
  apply h.of_eq
  intro z
  simp [get,readField,Function.comp_def]
  congr 1

theorem get_agrees (slot : ℕ) (xs : List ℕ)
    (h : xs.getD slot 0 ≤ (encodeSymbols (encode xs)).length) :
    get slot (encodeSymbols (encode xs)) = xs.getD slot 0 := by
  let z := encodeSymbols (encode xs)
  have hr : readField slot z = field (xs.getD slot 0) := by
    simpa [readField,z,field,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval] using
      NaturalWordFrame.source_on_words [.emitWord (.cell slot)] xs (by simp [NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid])
  have hinj {i j : ℕ} (e : field i = field j) : i=j := by
    have h₁ := congrArg decodeSymbols e
    simp only [field,decodeSymbols_encode] at h₁
    let bit (s : Symbol) : Bool := s == Symbol.one
    have hbit (b : Bool) : bit (if b then Symbol.one else Symbol.zero) = b := by cases b <;> decide
    have h₂ := congrArg (fun w : List Symbol => w.tail.map bit) h₁
    simp only [encode,encodeNat,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.tail_cons,
      List.map_map,Function.comp_def,hbit,List.map_id_fun] at h₂
    simpa [Nat.fromBitsLE_bits] using congrArg Nat.fromBitsLE h₂
  change (List.range (z.length+1)).findIdx _ = xs.getD slot 0
  apply (List.findIdx_eq (by simpa [z] using Nat.lt_succ_of_le h)).mpr
  constructor
  · simp only [List.getElem_range,decide_eq_true_eq]
    exact hr
  · intro i hi
    simp only [List.getElem_range,hr,decide_eq_false_iff_not]
    intro he
    have eq := hinj (hr.symm.trans he)
    omega

end FairDivision.Optimization.BoundedLaxFieldsFP
