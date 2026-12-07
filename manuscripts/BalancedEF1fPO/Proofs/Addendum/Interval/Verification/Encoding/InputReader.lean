import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputStreamFP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicValuationRowsFP

/-! Read the original public interval file into rational valuation rows and its two signed bounds. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.InputReader
open Complexity Complexity.Tactic.PolyTime Optimization.BooleanWordCodecsTM2
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
open SpernerPublicInputValidation

def initial (z : List Bool) := z.take (z.length-(finalSuffix z).length)
def twoHeader := lengthPrefixedNatBits 1 ++ lengthPrefixedNatBits 2
def block (xs : List ℕ) := encodeSymbols (encode xs)
noncomputable def read (z : List Bool) :=
  SpernerPublicValuationRowsFP.run (initial z) ++
    (SpernerPublicValuationRowsFP.run (twoHeader++finalSuffix z)).drop (block [1,2]).length

theorem suffix {n m : ℕ} (hn : 0<n) (v : Fin n → Fin m → ℚ) (tail : List Bool) :
    finalSuffix (rationalInstanceBits v++tail)=tail := by
  let z := rationalInstanceBits v++tail
  let t := rationalTableBits v++tail
  have hN : decodeLengthPrefixedNatPrefix z = some (n,lengthPrefixedNatBits m++t) := by
    simpa [z,t,rationalInstanceBits,List.append_assoc] using decodeLengthPrefixedNatPrefix_append n (lengthPrefixedNatBits m++t)
  have sk := (Hardness.PublicNaturalFieldFP.parser_success _ _ _ hN).1
  have hM : decodeLengthPrefixedNatPrefix (Hardness.PublicNaturalFieldFP.skip z) = some (m,t) := by
    rw [sk]; exact decodeLengthPrefixedNatPrefix_append m t
  have sk' := (Hardness.PublicNaturalFieldFP.parser_success _ _ _ hM).1
  have hcard : n*m ≤ cap z := by
    have h := SpernerRawGridDirectStreamWordBound.table_count_le_bits v
    dsimp [cap,z,rationalInstanceBits]; simp only [List.length_append]; omega
  have hc : count z=n*m := by
    rw [count,agents,items,Hardness.PublicNaturalFieldFP.readCapped_success cap id z _ _ hN,
      Hardness.PublicNaturalFieldFP.readCapped_success cap Hardness.PublicNaturalFieldFP.skip z _ _ hM]
    by_cases hm : m=0
    · simp [hm]
    · have h1 := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hm)
      have h2 := Nat.le_mul_of_pos_left m hn
      simp [min_eq_left (h1.trans hcard),min_eq_left (h2.trans hcard)]
  have step (q : ℚ) (s : List Bool) : SpernerCanonicalStreamFP.entrySkip (rationalEntryBits q++s)=s := by
    apply (SpernerCanonicalStreamFP.entrySplit_of_parse _ (rationalBinaryEncoding.encode q) s ?_).1
    simpa [rationalEntryBits,List.append_assoc] using parseRationalEntryPrefix_symbols (rationalBinaryEncoding.encode q) s
  have hit (qs : List ℚ) : SpernerCanonicalStreamFP.entrySkip^[qs.length] (rationalEntriesBits qs++tail)=tail := by
    induction qs with
    | nil => rfl
    | cons a qs ih =>
      rw [List.length_cons,Function.iterate_succ_apply]
      change SpernerCanonicalStreamFP.entrySkip^[qs.length]
        (SpernerCanonicalStreamFP.entrySkip ((rationalEntryBits a++rationalEntriesBits qs)++tail))=tail
      rw [List.append_assoc,step]; exact ih
  change finalSuffix z=tail
  rw [finalSuffix_eq,advance_eq,hc]
  change SpernerCanonicalStreamFP.entrySkip^[n*m] (Hardness.PublicNaturalFieldFP.skip (Hardness.PublicNaturalFieldFP.skip z))=tail
  rw [sk']
  simpa only [t,rationalTableBits_eq_entriesBits,rationalTableEntries_length] using hit (rationalTableEntries v)

set_option maxHeartbeats 1200000 in
theorem read_mem_FP : read ∈ FP := by
  unfold read
  have hi : initial ∈ FP := take_mem_FP id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.length finalSuffix_mem_FP))
  have hq : (fun z => SpernerPublicValuationRowsFP.run (twoHeader ++ finalSuffix z)) ∈ FP := mem_FP_comp (Cobham.appendFn_mem_FP (constFn_mem_FP twoHeader) finalSuffix_mem_FP) SpernerPublicValuationRowsFP.run_mem_FP
  exact Cobham.appendFn_mem_FP (mem_FP_comp hi SpernerPublicValuationRowsFP.run_mem_FP)
    (drop_mem_FP hq (UnaryFn.const (block [1,2]).length))

set_option maxHeartbeats 1300000 in
theorem read_input {n m : ℕ} (hn : 0<n) (v : Fin n → Fin m → ℚ) (lo hi : ℚ) :
    read (inputBits v lo hi)=block ([n,m]++encodeRows v++encodeRational lo++encodeRational hi) := by
  let q : Fin 1 → Fin 2 → ℚ := fun _ => Fin.cons lo (Fin.cons hi Fin.elim0)
  let a : SpernerPublicAllocationRelation.Instance := ⟨n,m,hn,v⟩
  let b : SpernerPublicAllocationRelation.Instance := ⟨1,2,by decide,q⟩
  let t := rationalEntryBits lo++rationalEntryBits hi
  have ht : inputBits v lo hi = rationalInstanceBits v++t := by simp [inputBits,t,List.append_assoc]
  have hs := suffix hn v t
  have hx : initial (inputBits v lo hi)=SpernerPublicAllocationRelation.source a := by
    rw [initial,ht,hs,List.length_append,Nat.add_sub_cancel,List.take_left]; rfl
  have ht' : twoHeader++finalSuffix (inputBits v lo hi)=SpernerPublicAllocationRelation.source b := by
    rw [ht,hs]
    change twoHeader++t=twoHeader++rationalTableBits q
    apply congrArg (fun u : List Bool => twoHeader++u)
    have r1 : List.finRange 1=[0] := rfl
    have r2 : List.finRange 2=[0,1] := rfl
    rw [rationalTableBits,r1,r2]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  have eq (xs ys : List ℕ) : block (xs++ys)=block xs++block ys := by
    simp [block,encodeSymbols,encode,List.flatMap_append]
  have hq : encodeRows q=encodeRational lo++encodeRational hi := by
    have r1 : List.ofFn (fun i => encodeVector (q i))=[encodeVector (q 0)] := rfl
    rw [encodeRows,r1]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    change encodeVector (Fin.cons lo (Fin.cons hi Fin.elim0))=_
    rw [encodeVector_cons,encodeVector_cons]
    have ee : encodeVector (Fin.elim0 : Fin 0 → ℚ)=[] := rfl
    rw [ee,List.append_nil]
  rw [read,hx,ht',SpernerPublicValuationRowsFP.run_on_source,SpernerPublicValuationRowsFP.run_on_source]
  change block ([n,m]++encodeRows v)++(block ([1,2]++encodeRows q)).drop (block [1,2]).length=_
  rw [hq,eq [1,2],List.drop_left]
  simp only [eq,List.append_assoc]

end FairDivision.FE.MixedManna.Interval.InputReader
