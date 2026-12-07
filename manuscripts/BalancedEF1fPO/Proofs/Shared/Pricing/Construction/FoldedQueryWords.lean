import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedDyadicParameters
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPointWord
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedSelectedWords

/-! From dyadic height and the original rational query through the first real LP to the second LP's literal query word. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.FoldedQueryWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FoldedNativeInput UniformLaxProgramFP
open RationalWordOpsFP Lax109476.RationalEncoding Lax109476.RationalCertificates Lax109476Proofs.WordDecoding
abbrev W := List Bool
def input {n m : ℕ} (b : ℕ) (M lam rho : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :=
  pair (FoldedNativeInput.source b M lam w v) (rat rho)
def nOf (z : W) := agents (pairFst z)
def mOf (z : W) := items (pairFst z)
def bOf (z : W) := depth (pairFst z)
def kOf (z : W) := FoldedDyadicParameters.depth (nOf z) (mOf z) (bOf z)
def raw (z : W) := pairFst (pairFst z)
def index (z : W) := (pairSnd z).length
noncomputable def weight (z : W) :=
  let rho := pairSnd (pairFst z)
  run .add rho (run .mul (run .sub (rat 1) (run .mul (FoldedWordLinear.natRat (agents (raw z))) rho)) (wAt raw index z))
noncomputable def prepare (z : W) :=
  let u := pairFst z
  pair (List.replicate (nOf z) true) (pair (List.replicate (mOf z) true) (pair (List.replicate (kOf z) true)
    (pair (pair (radius u) (penalty u)) (pair (emit nOf weight z) (values u)))))
noncomputable def next (z : W) :=
  let n:=nOf z; let m:=mOf z; let b:=bOf z; let src:=pairFst z; let native:=prepare z
  BoundedLaxFieldsFP.field n ++ BoundedLaxFieldsFP.field m ++
    FoldedDyadicParameters.powerField (FoldedDyadicParameters.denExp n m b) ++
    FoldedDyadicParameters.powerField (FoldedDyadicParameters.scalarExp b) ++
    values src ++ pairSnd z ++ radius src ++ penalty src ++ weights src ++
    FoldedPointWord.point (pair native (FoldedWordProgram.solve native))
private theorem dims : UnaryFn nOf ∧ UnaryFn mOf ∧ UnaryFn bOf :=
  ⟨dimensions.1.comp Cobham.fstBlock_mem_FP, dimensions.2.1.comp Cobham.fstBlock_mem_FP,
    dimensions.2.2.comp Cobham.fstBlock_mem_FP⟩
private theorem depth_fp : UnaryFn kOf :=
  (FoldedDyadicParameters.parameters_unary dims.1 dims.2.1 dims.2.2).2.2
private theorem weight_fp : weight∈FP := by
  have hr : raw∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have rho := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
  have base := run_mem_FP .sub (constFn_mem_FP (rat 1))
    (run_mem_FP .mul (FoldedWordLinear.nat_fp (dimensions.1.comp hr)) rho)
  exact run_mem_FP .add rho (run_mem_FP .mul base (w_fp hr (show UnaryFn index from UnaryFn.index)))
theorem prepare_fp : prepare∈FP := by
  exact Cobham.pairFn_mem_FP dims.1.mem_FP (Cobham.pairFn_mem_FP dims.2.1.mem_FP (Cobham.pairFn_mem_FP depth_fp.mem_FP
    (Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP (mem_FP_comp (g:=radius) Cobham.fstBlock_mem_FP coordinates.1)
      (mem_FP_comp (g:=penalty) Cobham.fstBlock_mem_FP coordinates.2.1)) (Cobham.pairFn_mem_FP (emit_fp dims.1 weight_fp)
      (mem_FP_comp (g:=values) Cobham.fstBlock_mem_FP coordinates.2.2.2)))))
theorem prepare_exact {n m : ℕ} (b : ℕ) (M lam rho : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :
    prepare (input b M lam rho w v) = FoldedNativeInput.source (FoldedPricePrecision.depth n m (2^b))
      M lam (spernerRationalWeight n rho w) v := by
  let z := input b M lam rho w v
  have hn : nOf z=n := by simp [nOf,z,input,agents,FoldedNativeInput.source]
  have hm : mOf z=m := by simp [mOf,z,input,items,agents,tail,FoldedNativeInput.source]
  have hb : bOf z=b := by simp [bOf,z,input,depth,items,agents,tail,FoldedNativeInput.source]
  have hh (i : Fin n) : weight (child z i)=rat (spernerRationalWeight n rho w i) := by
    have h := w_correct b M lam w v raw index (child z i) i (by simp [raw,child,z,input]) (by simp [index,child])
    unfold weight
    rw [h]
    simp [raw,child,z,input,agents,FoldedNativeInput.source,FoldedWordLinear.nat_word,run_rat,Op.eval,spernerRationalWeight]
  have he := OptimalPrimalWordFP.emit_vector nOf weight z _ hn hh
  change prepare z=_
  simp only [prepare,kOf,hn,hm,hb,←(FoldedDyadicParameters.agree n m b).2.2, he]
  simp [z,input,FoldedNativeInput.source,radius,penalty,values,payload,tail,RationalWordOpsFP.block,chunk]
theorem next_fp : next∈FP := by
  obtain ⟨hD,hC,hk⟩ := FoldedDyadicParameters.parameters_unary dims.1 dims.2.1 dims.2.2
  have rawProj {f : W → W} (h : f∈FP) := mem_FP_comp Cobham.fstBlock_mem_FP h
  have hp := mem_FP_comp (Cobham.pairFn_mem_FP prepare_fp (mem_FP_comp prepare_fp FoldedWordProgram.solve_fp))
    FoldedPointWord.point_fp
  have hd := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (BoundedLaxFieldsFP.field_fp dims.1)
    (BoundedLaxFieldsFP.field_fp dims.2.1)) (FoldedDyadicParameters.powerField_fp hD)) (FoldedDyadicParameters.powerField_fp hC)
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hd (rawProj coordinates.2.2.2)) Cobham.sndBlock_mem_FP)
    (rawProj coordinates.1)) (rawProj coordinates.2.1)) (rawProj coordinates.2.2.1)) hp
theorem next_exact {n m : ℕ} (b : ℕ) (V lam rho : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ)
    (x : FoldedPriceProgram.Vector n m (FoldedPricePrecision.depth n m (2^b)))
    (y : Fin (FoldedPriceProgram.constraints n m (FoldedPricePrecision.depth n m (2^b))) → ℚ)
    (h : Lax109476Proofs.RamUniformSolver.solve (encodeProgram (FoldedPriceProgram.program
      (FoldedPricePrecision.depth n m (2^b)) v (spernerRationalWeight n rho w) (4*V+1) lam))=encodeCertificate (.optimal x y)) :
    next (input b (4*V+1) lam rho w v)=chunk ((FoldedSelectedWords.query (H:=2^b) v rho lam V w x).encode) := by
  let z := input b (4*V+1) lam rho w v
  have hn : nOf z=n := by simp [nOf,z,input,agents,FoldedNativeInput.source]
  have hm : mOf z=m := by simp [mOf,z,input,items,agents,tail,FoldedNativeInput.source]
  have hb : bOf z=b := by simp [bOf,z,input,depth,items,agents,tail,FoldedNativeInput.source]
  change next z=_
  simp only [next,hn,hm,hb,show prepare z=_ from prepare_exact b (4*V+1) lam rho w v,
    FoldedWordProgram.solve_exact,h,FoldedPointWord.point_exact,FoldedDyadicParameters.powerField_exact,
    ← (FoldedDyadicParameters.agree n m b).1,← (FoldedDyadicParameters.agree n m b).2.1]
  simp [z,input,FoldedNativeInput.source,FoldedSelectedWords.query,SpernerQPPaddedKKTQuery.encode,
    SpernerQPPaddedKKTQuery.payload,values,weights,radius,penalty,payload,tail,BoundedLaxFieldsFP.field,
    rat,block,chunk,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append,List.append_assoc]
end FairDivision.FE.MixedManna.FoldedQueryWords
