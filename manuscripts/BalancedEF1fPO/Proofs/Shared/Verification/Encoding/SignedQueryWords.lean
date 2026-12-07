import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.SignedPriceParameters
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.SignedFoldedWords
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedQueryWords

/-! Compile the signed first-LP reply and the original active-row resolution into the historical KKT query. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace FairDivision.FE.MixedManna.Interval.SignedQueryWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FoldedNativeInput UniformLaxProgramFP
open RationalWordOpsFP Lax109476.RationalEncoding Lax109476.RationalCertificates
abbrev W := List Bool
def input {n m : ℕ} (b : ℕ) (lo hi M lam rho : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :=
  pair (FoldedQueryWords.input b M lam rho w v) (pair (rat lo) (rat hi))
def base (z : W) := pairFst (pairFst z)
def N (z : W) := agents (base z)
def M (z : W) := items (base z)
def B (z : W) := depth (base z)
def E (z : W) := SignedPriceParameters.workExp (N z) (M z) (B z)
def rho (z : W) := pairSnd (pairFst z)
def shifted (z : W) := pair (pair (pairFst (base z)) (pair (pairFst (tail (base z)))
    (pair (List.replicate (E z) true) (payload (base z)))) ) (rho z)
noncomputable def native (z : W) := FoldedQueryWords.prepare (shifted z)
noncomputable def reply (z : W) := SignedFoldedWords.solve (pair (native z) (pairSnd z))
noncomputable def next (z : W) :=
  BoundedLaxFieldsFP.field (N z) ++ BoundedLaxFieldsFP.field (M z) ++
    FoldedDyadicParameters.powerField (SignedPriceParameters.denExp (N z) (M z) (B z)) ++
    FoldedDyadicParameters.powerField (FoldedDyadicParameters.scalarExp (B z)) ++
    values (base z) ++ rho z ++ radius (base z) ++ penalty (base z) ++ weights (base z) ++
    FoldedPointWord.point (pair (native z) (reply z))
def query {n m k : ℕ} (b : ℕ) (v : Fin n → Fin m → ℚ) (rho M lam : ℚ) (w : Fin n → ℚ)
    (x : FoldedPriceProgram.Vector n m k) : SpernerQPPaddedKKTQuery :=
  ⟨n,m,v,rho,M,lam,w,(FoldedPriceProgram.unpack M x).original,
    PriceMaskBits.denCap (PriceKKTData.bitCap n m (2^b)),4*(2^b)^6⟩

theorem next_fp : next∈FP := by
  have baseFP : base∈FP:=mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hn := dimensions.1.comp baseFP
  have hm := dimensions.2.1.comp baseFP
  have hb := dimensions.2.2.comp baseFP
  have hp := SignedPriceParameters.parameters_unary hn hm hb
  have sc := (FoldedDyadicParameters.parameters_unary hn hm hb).2.1
  have rhoFP : rho∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
  have ta : tail∈FP:=Cobham.sndBlock_mem_FP
  have data : payload∈FP:=mem_FP_comp (mem_FP_comp ta ta) ta
  have sha : shifted∈FP:=mem_FP_pair (mem_FP_pair (mem_FP_comp baseFP Cobham.fstBlock_mem_FP)
    (mem_FP_pair (mem_FP_comp (mem_FP_comp baseFP ta) Cobham.fstBlock_mem_FP)
    (mem_FP_pair hp.2.mem_FP (mem_FP_comp (g:=payload) baseFP data)))) rhoFP
  have nat : native∈FP:=mem_FP_comp sha FoldedQueryWords.prepare_fp
  have rep : reply∈FP:=mem_FP_comp (mem_FP_pair nat Cobham.sndBlock_mem_FP) SignedFoldedWords.solve_fp
  have point := mem_FP_comp (mem_FP_pair nat rep) FoldedPointWord.point_fp
  have hdr := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (BoundedLaxFieldsFP.field_fp hn) (BoundedLaxFieldsFP.field_fp hm))
    (FoldedDyadicParameters.powerField_fp hp.1)) (FoldedDyadicParameters.powerField_fp sc)
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hdr (mem_FP_comp (g:=values) baseFP coordinates.2.2.2))
    rhoFP) (mem_FP_comp (g:=radius) baseFP coordinates.1)) (mem_FP_comp (g:=penalty) baseFP coordinates.2.1))
    (mem_FP_comp (g:=weights) baseFP coordinates.2.2.1)) point

theorem next_exact {n m : ℕ} (b : ℕ) (lo hi M lam rho : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :
    let k:=FoldedPricePrecision.depth n m (2^(SignedPriceParameters.workExp n m b))
    ∀ (x : FoldedPriceProgram.Vector n m k) (d : Fin (FoldedPriceProgram.constraints n m k)→ℚ),
      Lax109476Proofs.RamUniformSolver.solve
        (encodeProgram (FoldedObjective.program k v (spernerRationalWeight n rho w) lo hi M lam))=encodeCertificate (.optimal x d) →
      next (input b lo hi M lam rho w v)=chunk (query b v rho M lam w x).encode := by
  intro k x d hs
  let z:=input b lo hi M lam rho w v
  let e:=SignedPriceParameters.workExp n m b
  let t:=FoldedNativeInput.source k M lam (spernerRationalWeight n rho w) v
  have hn : N z=n := by simp [N,z,base,input,FoldedQueryWords.input,FoldedNativeInput.source,agents]
  have hm : SignedQueryWords.M z=m := by simp [SignedQueryWords.M,z,base,input,FoldedQueryWords.input,FoldedNativeInput.source,items,agents,tail]
  have hb : B z=b := by simp [B,z,base,input,FoldedQueryWords.input,FoldedNativeInput.source,depth,items,agents,tail]
  have sh : shifted z=FoldedQueryWords.input e M lam rho w v := by
    simp only [shifted,E,hn,hm,hb]
    simp [e,z,input,base,SignedQueryWords.rho,FoldedQueryWords.input,FoldedNativeInput.source,payload,tail]
  have nt : native z=t := by rw [native,sh,FoldedQueryWords.prepare_exact]
  have rp : reply z=chunk (encodeCertificate (.optimal x d)) := by
    rw [reply,nt,show pairSnd z=pair (rat lo) (rat hi) by simp [z,input]]
    change SignedFoldedWords.solve (SignedFoldedWords.source k lo hi M lam (spernerRationalWeight n rho w) v)=_
    rw [SignedFoldedWords.solve_exact,hs]
  change next z=_
  rw [next,hn,hm,hb,nt,rp,FoldedPointWord.point_exact]
  simp only [FoldedDyadicParameters.powerField_exact,←(SignedPriceParameters.agree n m b).1,
    ←(FoldedDyadicParameters.agree n m b).2.1]
  simp [query,z,input,base,SignedQueryWords.rho,FoldedQueryWords.input,FoldedNativeInput.source,
    SpernerQPPaddedKKTQuery.encode,SpernerQPPaddedKKTQuery.payload,values,weights,radius,penalty,payload,tail,
    BoundedLaxFieldsFP.field,rat,block,chunk,BooleanWordCodecsTM2.encodeSymbols,
    Lax759944.BinaryWordEncoding.encode,List.flatMap_append,List.append_assoc]
end FairDivision.FE.MixedManna.Interval.SignedQueryWords
