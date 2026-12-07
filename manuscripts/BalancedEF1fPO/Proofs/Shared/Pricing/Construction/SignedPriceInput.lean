import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.SignedPricePipeline
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxPrimalReplyHeight

/-! Price precision from the actual signed input length; the caller supplies only the valuations, weights and scalar parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace FairDivision.FE.MixedManna.Interval.SignedPriceInput
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FoldedNativeInput RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding Lax109476Proofs.RationalArithmeticBounds
abbrev W := List Bool
def setPrecision (z : W) :=
  let u:=SignedQueryWords.base z
  pair (pair (pair (pairFst u) (pair (pairFst (tail u)) (pair (List.replicate z.length true) (payload u)))) (SignedQueryWords.rho z)) (pairSnd z)
abbrev input {n m : ℕ} (lo hi M lam rho : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :=
  SignedQueryWords.input 0 lo hi M lam rho w v
theorem setPrecision_fp : setPrecision∈FP := by
  have base : SignedQueryWords.base∈FP:=mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have pay : payload∈FP:=mem_FP_comp (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.sndBlock_mem_FP) Cobham.sndBlock_mem_FP
  have rn:=mem_FP_comp base Cobham.fstBlock_mem_FP
  have rm:=mem_FP_comp (mem_FP_comp base Cobham.sndBlock_mem_FP) Cobham.fstBlock_mem_FP
  have rho : SignedQueryWords.rho∈FP:=mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
  exact mem_FP_pair (mem_FP_pair (mem_FP_pair rn (mem_FP_pair rm
    (mem_FP_pair (UnaryFn.length id_mem_FP).mem_FP (mem_FP_comp (g:=payload) base pay)))) rho) Cobham.sndBlock_mem_FP
theorem setPrecision_input {n m : ℕ} (lo hi M lam rho : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :
    let z:=input lo hi M lam rho w v
    setPrecision z=SignedQueryWords.input z.length lo hi M lam rho w v := by
  simp [setPrecision,input,SignedQueryWords.input,FoldedQueryWords.input,SignedQueryWords.base,
    SignedQueryWords.rho,FoldedNativeInput.source,payload,tail]
theorem bounds {n m : ℕ} (lo hi M lam rho : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :
    let h := 2^(input lo hi M lam rho w v).length
    n ≤ h ∧ m ≤ h ∧ Height lo h ∧ Height hi h ∧ Height M h ∧ Height lam h ∧ Height rho h ∧
    (∀ i, Height (w i) h) ∧ (∀ i g, Height (v i g) h) := by
  let B:=(input lo hi M lam rho w v).length
  let bits:=Lax759944.BinaryWordEncoding.bitSize
  have bitLen (xs : List ℕ) : bits xs ≤ (block xs).length := by
    unfold block
    rw [BooleanWordCodecsTM2.encodeSymbols_length]
    change bits xs≤2*bits xs; omega
  have sizes : n≤B ∧ m≤B ∧ (rat lo).length≤B ∧ (rat hi).length≤B ∧ (rat M).length≤B ∧
      (rat lam).length≤B ∧ (rat rho).length≤B ∧ (block (encodeVector w)).length≤B ∧ (block (encodeRows v)).length≤B := by
    simp only [B,input,SignedQueryWords.input,FoldedQueryWords.input,FoldedNativeInput.source,pair_length,
      List.length_replicate]
    omega
  obtain ⟨hn,hm,l,h,rad,lam',rho',wlen,vlen⟩ := sizes
  have scalar (q : ℚ) (hq : (rat q).length≤B) : Height q (2^B) :=
    Lax109476Proofs.RamTrajectoryBounds.height_of_encoding q B ((bitLen (encodeRational q)).trans hq)
  have rowBound (i : Fin n) : bits (encodeVector (v i)) ≤ bits (encodeRows v) := by
    let xs := List.ofFn (fun j => encodeVector (v j))
    have hmem : encodeVector (v i) ∈ xs := List.mem_ofFn.mpr ⟨i,rfl⟩
    simpa only [List.flatMap_id, id_eq, bits, xs, encodeRows] using
      bitSize_component_le_flatMap xs id (encodeVector (v i)) hmem
  have pow := (Nat.lt_two_pow_self (n:=B)).le
  exact ⟨hn.trans pow,hm.trans pow,scalar lo l,scalar hi h,scalar M rad,scalar lam lam',scalar rho rho',
    primalHeight_of_encodeVector_bits w B ((bitLen _).trans wlen),
    fun i => primalHeight_of_encodeVector_bits (v i) B ((rowBound i).trans ((bitLen _).trans vlen))⟩
end FairDivision.FE.MixedManna.Interval.SignedPriceInput
