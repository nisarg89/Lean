import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedQueryWords
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxPrimalReplyHeight

/-! Choose the exact-price computation's dyadic precision from the original query's binary length. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.PricePrecision
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP FoldedNativeInput
open Lax109476.RationalEncoding Lax109476Proofs.RationalArithmeticBounds Lax109476Proofs.WordDecoding
abbrev W := List Bool
def raise (z : W) := let u:=pairFst z
  pair (pair (pairFst u) (pair (pairFst (tail u)) (pair (List.replicate z.length true) (payload u)))) (pairSnd z)
theorem raise_fp : raise∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have s:=Cobham.sndBlock_mem_FP
  have p : payload∈FP:=mem_FP_comp (mem_FP_comp s s) s
  exact mem_FP_pair (mem_FP_pair (mem_FP_comp f f) (mem_FP_pair (mem_FP_comp (mem_FP_comp f s) f)
    (mem_FP_pair (UnaryFn.length id_mem_FP).mem_FP (mem_FP_comp (g:=payload) f p)))) s
theorem correct {n m : ℕ} (M lam rho : ℚ) (w : Fin n→ℚ) (v : Fin n→Fin m→ℚ) :
    let z:=FoldedQueryWords.input 0 M lam rho w v
    raise z=FoldedQueryWords.input z.length M lam rho w v := by
  simp [raise,FoldedQueryWords.input,FoldedNativeInput.source,payload,tail]
theorem bounds {n m : ℕ} (M lam rho : ℚ) (w : Fin n→ℚ) (v : Fin n→Fin m→ℚ) :
    let B:=(FoldedQueryWords.input 0 M lam rho w v).length
    n≤2^B ∧ m≤2^B ∧ (∀i g,Height (v i g) (2^B)) ∧ Height rho (2^B) ∧ Height M (2^B) ∧
    Height lam (2^B) ∧ (∀i,Height (w i) (2^B)) := by
  let B:=(FoldedQueryWords.input 0 M lam rho w v).length
  let bits:=Lax759944.BinaryWordEncoding.bitSize
  have bitLen (xs : List ℕ) : bits xs ≤ (block xs).length := by
    unfold block
    rw [BooleanWordCodecsTM2.encodeSymbols_length]
    change bits xs≤2*bits xs
    omega
  have sizes : n≤B ∧ m≤B ∧ (rat M).length≤B ∧ (rat lam).length≤B ∧ (rat rho).length≤B ∧
      (block (encodeVector w)).length≤B ∧ (block (encodeRows v)).length≤B := by
    simp only [B,FoldedQueryWords.input,FoldedNativeInput.source,pair_length,List.length_replicate]
    omega
  obtain ⟨hn,hm,rad,pen,shift,weights,rows⟩:=sizes
  have scalar (q : ℚ) (hq : (rat q).length≤B) : Height q (2^B) :=
    Lax109476Proofs.RamTrajectoryBounds.height_of_encoding q B ((bitLen _).trans hq)
  have rowBound (i : Fin n) : bits (encodeVector (v i)) ≤ bits (encodeRows v) := by
    let xs:=List.ofFn (fun j=>encodeVector (v j))
    have hmem : encodeVector (v i)∈xs:=List.mem_ofFn.mpr ⟨i,rfl⟩
    simpa only [List.flatMap_id,id_eq,bits,xs,encodeRows] using bitSize_component_le_flatMap xs id _ hmem
  have pow:=(Nat.lt_two_pow_self (n:=B)).le
  exact ⟨hn.trans pow,hm.trans pow,fun i=>primalHeight_of_encodeVector_bits (v i) B ((rowBound i).trans ((bitLen _).trans rows)),
    scalar rho shift,scalar M rad,scalar lam pen,primalHeight_of_encodeVector_bits w B ((bitLen _).trans weights)⟩
end FairDivision.FE.MixedManna.PricePrecision
