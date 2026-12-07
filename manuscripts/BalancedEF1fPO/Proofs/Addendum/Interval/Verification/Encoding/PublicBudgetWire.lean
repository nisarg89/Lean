import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SourceProfile
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.CanonicalUniformPipeline
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP
import Lax759944Proofs.Encoding

/-! The physical fixed-agent clock retains the complete original bit input, including both signed bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FairDivision.FE.MixedManna.Interval.PublicBudgetWire
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime BoundedLaxFieldsFP RationalWordOpsFP UniformLaxProgramFP
open Lax759944.BinaryWordEncoding
abbrev W := List Bool
noncomputable def m (z:W) := min z.length (IntegralSourceFields.items z)
noncomputable def n (z:W) := if m z=0 then 0 else min z.length (get 0 (SourceProfile.raw z))
noncomputable def fields (z:W) := [n z,m z,z.length]++z.map Bool.toNat
noncomputable def prepare (z:W) := block (fields z)
private theorem limited (z:W) : n z≤z.length ∧ m z≤z.length := by
  refine ⟨?_,min_le_left ..⟩
  unfold n
  split <;> first | exact Nat.zero_le _ | exact min_le_left .. 
noncomputable def token (z:W) : UniformMixedRulerTokensRAM.Input 0 1 := ⟨fields z,by
  have all:=Lax759944Proofs.Encoding.length_le_bitSize (fields z)
  have len:(fields z).length=z.length+3:=by simp [fields] <;> omega
  obtain ⟨hn,hm⟩:=limited z
  have n':(fields z)[0]! = n z:=rfl
  have m':(fields z)[1]! = m z:=rfl
  rw [n',m']
  omega⟩
noncomputable def padded (A:ℕ) (z:W) := UniformMixedRulerReservoirTM2.outputWords 0 1 1 A 0 (token z)
private def inputPlan : NaturalWordFrame.Plan := [.emitSlice (.literal 1) (.cell 0)]
noncomputable def originalFields := NaturalWordFrame.source inputPlan
private def bitPlan : NaturalWordFrame.Plan := [.emitSlice (.add (.literal 4) (.cell 0)) (.literal 1)]
noncomputable def payloadBit (u:W) := NaturalWordFrame.source bitPlan (field (pairSnd u).length ++ pairFst u)
noncomputable def unpack (u:W) := emit (get 2) (fun z=>if payloadBit z=field 1 then [true] else [false]) (originalFields u)
private theorem mapBits (z:W) : (List.range z.length).map (fun i=>z.getD i false)=z:=by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range];exact List.getD_eq_getElem _ false hj
private theorem block_join (a b:List ℕ) : block (a++b)=block a++block b:=by
  simp [block,BooleanWordCodecsTM2.encodeSymbols,encode,List.flatMap_append]
private theorem block_bits (z:W) : block (z.map Bool.toNat)=z.flatMap (fun b=>if b then field 1 else field 0):=by
  induction z with
  | nil=>rfl
  | cons h t ih=>
    change block ([h.toNat]++t.map Bool.toNat)=_ 
    rw [block_join,ih];cases h <;> rfl
theorem physical : prepare∈FP ∧ unpack∈FP := by
  have B:=UnaryFn.length id_mem_FP
  have M:UnaryFn m:=B.min ((get_unary 1).comp InputReader.read_mem_FP)
  have N:UnaryFn n:=(UnaryFn.ite (FPPred.eq M (UnaryFn.const 0)) (UnaryFn.const 0) (B.min ((get_unary 0).comp SourceProfile.raw_fp)))
  have chunk:=(FPPred.getBit Cobham.fstBlock_mem_FP UnaryFn.index).ite_mem_FP (constFn_mem_FP (field 1)) (constFn_mem_FP (field 0))
  have data:=flatMap_range_mem_FP chunk id_mem_FP
  have start:=Cobham.appendFn_mem_FP (field_fp N) (Cobham.appendFn_mem_FP (field_fp M) (Cobham.appendFn_mem_FP (field_fp B) data))
  have fld:payloadBit∈FP:=mem_FP_comp (Cobham.appendFn_mem_FP (field_fp UnaryFn.index) Cobham.fstBlock_mem_FP) (NaturalWordFrame.source_mem_FP bitPlan)
  have read:=(FPWordPredicates.wordEq fld (constFn_mem_FP (field 1))).ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false])
  refine ⟨mem_FP_of_eq start ?_,mem_FP_comp (NaturalWordFrame.source_mem_FP inputPlan) (emit_fp (get_unary 2) read)⟩
  intro z
  change field (n z)++(field (m z)++(field z.length++_))=block (fields z)
  rw [show fields z=[n z]++([m z]++([z.length]++z.map Bool.toNat)) from rfl,block_join,block_join,block_join,block_bits]
  congr 1
  congr 1
  congr 1
  conv_rhs => rw [←mapBits z,List.flatMap_map]
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate,Function.comp_apply,List.getD_eq_getElem?_getD,id_eq]

theorem size (z:W) : UniformMixedRulerTokensRAM.length (token z)≤7*(z.length+1) := by
  change bitSize (n z::m z::z.length::z.map Bool.toNat)≤_
  have tail (bs:W):bitSize (bs.map Bool.toNat)≤2*bs.length:=by
    induction bs with
    | nil=>rfl
    | cons b t ih=>cases b <;> simp only [List.map_cons,Lax759944Proofs.Encoding.bitSize_cons,List.length_cons] <;>
        change _+1+bitSize (t.map Bool.toNat)≤_ <;> norm_num [Nat.bits] <;> omega
  have wid (k:ℕ):k.bits.length≤k:=by simpa only [Nat.size_eq_bits_len] using Lax109476Proofs.RationalSizeBounds.size_le_self k
  simp only [Lax759944Proofs.Encoding.bitSize_cons]
  have := limited z;have := tail z;have := wid (n z);have := wid (m z);have := wid z.length
  omega
theorem preserves (A:ℕ) (z:W) : unpack (block (padded A z))=z := by
  let xs:=fields z
  let W':=UniformMixedRulerTokensRAM.ruler 1 A 0 (token z)
  have orig:originalFields (block (padded A z))=block xs:=by
    have e:=NaturalWordFrame.source_on_words inputPlan (ImpInputReservoir.paddedWords xs W') (by simp [inputPlan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval,ImpInputReservoir.paddedWords];omega)
    change originalFields (block (ImpInputReservoir.paddedWords xs W'))=block xs
    simpa [originalFields,block,inputPlan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,ImpInputReservoir.paddedWords] using e
  have num:get 2 (block xs)=z.length:=by
    apply BoundedLaxFieldsFP.get_agrees 2 xs
    have := Lax759944Proofs.Encoding.length_le_bitSize xs
    have len:xs.length=z.length+3:=by simp [xs,fields] <;> omega
    rw [BooleanWordCodecsTM2.encodeSymbols_length];change z.length≤2*bitSize xs;omega
  have bit (i:ℕ) (hi:i<z.length) : payloadBit (child (block xs) i)=field (z.getD i false).toNat:=by
    let seq:=i::xs
    have app:field i++block xs=block seq:=(block_join [i] xs).symm
    have one : ((z.map Bool.toNat).drop i).take 1=[(z.getD i false).toNat]:=by
      rw [List.take_one_drop_eq_of_lt_length (by simpa using hi),List.getD_eq_getElem z false hi];simp
    have ex:=NaturalWordFrame.source_on_words bitPlan seq (by simp [bitPlan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval,seq,xs,fields];omega)
    simp only [payloadBit,child,pairFst_pair,pairSnd_pair,List.length_replicate,app]
    apply ex.trans
    apply congrArg block
    simpa [bitPlan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,seq,xs,fields,Nat.add_comm] using one
  rw [unpack,orig,emit,num]
  calc
    _=(List.range z.length).flatMap (fun i=>[z.getD i false]):=by
      apply List.flatMap_congr
      intro i hi
      have b:=bit i (List.mem_range.mp hi)
      rw [b];cases z.getD i false <;> decide
    _=z:=by rw [←List.map_eq_flatMap];exact mapBits z
theorem dims {n₀ m₀:ℕ} (hn:0<n₀) (v:Fin n₀→Fin m₀→ℚ) (lo hi:ℚ) :
    let z:=inputBits v lo hi
    m z=m₀ ∧ n z=(if m₀=0 then 0 else n₀) := by
  let z:=inputBits v lo hi
  have card:=tableEntryCost_card_le v
  have all:n₀*m₀≤z.length:=card.trans (by rw [←rationalTableBits_length];simp [z,inputBits,rationalInstanceBits];omega)
  have u:m₀≤z.length:=(Nat.le_mul_of_pos_left m₀ hn).trans all
  have mz:m z=m₀:=by simp [m,z,SourceProfile.m_exact hn v lo hi,min_eq_right u]
  refine ⟨mz,?_⟩
  unfold n;rw [mz]
  by_cases hm:m₀=0
  · simp [hm]
  · have hb:n₀≤z.length:=(Nat.le_mul_of_pos_right n₀ (Nat.pos_of_ne_zero hm)).trans all
    have read:=SourceProfile.raw_exact hn v lo hi
    have dims:=ComparisonRawInput.dims (SourceProfile.input hn v) (Nat.pos_of_ne_zero hm)
    rw [if_neg hm,if_neg hm,read,dims.1]
    exact min_eq_right hb
end FairDivision.FE.MixedManna.Interval.PublicBudgetWire
