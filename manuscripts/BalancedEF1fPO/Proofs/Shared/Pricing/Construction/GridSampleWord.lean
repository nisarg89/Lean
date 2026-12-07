import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.GridEquationWord

/-! A concrete face sample from one native exact LP solve, with a total lower-bound fallback. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.GridSampleWord
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP RationalWordOpsFP
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
abbrev W := List Bool
noncomputable def shifted (low : W → W) (z : W) :=
  let original:=pairFst (pairFst z)
  let i:=(pairSnd z).length
  run .add (low (child original i)) (OptimalPrimalWordFP.read (fun u => (pairSnd u).length) (fun u=>pairSnd (pairFst u)) z)
noncomputable def sample (c : W → ℕ) (low program : W → W) (z : W) :=
  let answer:=UniformLaxSolverFP.run (program z)
  if BoundedLaxFieldsFP.get 0 answer=0 then
    emit (fun p=>c (pairFst p)) (shifted low) (pair z answer)
  else emit c low z
theorem sample_fp {c : W → ℕ} {low P : W → W} (hc : UnaryFn c) (hl : low∈FP) (hP : P∈FP) :
    sample c low P∈FP := by
  have ha := mem_FP_comp hP UniformLaxSolverFP.run_fp
  have hctx := Cobham.pairFn_mem_FP id_mem_FP ha
  have hsrc := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hrep := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
  have hlow := mem_FP_comp (Cobham.pairFn_mem_FP hsrc UnaryFn.index.mem_FP) hl
  have hcoord : shifted low∈FP := run_mem_FP .add hlow (OptimalPrimalWordFP.read_fp UnaryFn.index hrep)
  exact (FPPred.eq ((BoundedLaxFieldsFP.get_unary 0).comp ha) (UnaryFn.const 0)).ite_mem_FP
    (mem_FP_comp hctx (emit_fp (hc.comp Cobham.fstBlock_mem_FP) hcoord)) (emit_fp hc hl)
theorem sample_exact {d : ℕ} (rows : Fin d → (Fin d → ℚ) × ℚ) (lo : Fin d → ℚ)
    (c : W → ℕ) (low P : W → W) (z : W) (hc : c z=d) (hl : ∀j : Fin d,low (child z j)=rat (lo j))
    (hP : P z=chunk (encodeProgram (BoxedOmittedLP.program rows))) :
    sample c low P z=chunk (encodeVector ((BoxedOmittedLP.reply rows lo).getD lo)) := by
  let Q := BoxedOmittedLP.program rows
  obtain ⟨cert,hsol,valid⟩ := Lax109476Proofs.RamUniformSolver.correct _ _ Q
  let raw := chunk (encodeCertificate cert)
  have out : UniformLaxSolverFP.run (P z)=raw := by
    rw [hP]
    change UniformLaxSolverFP.run (chunk (encodeProgram Q))=_
    rw [show UniformLaxSolverFP.run (chunk (encodeProgram Q))=chunk (Lax109476Proofs.RamUniformSolver.solve (encodeProgram Q)) from UniformLaxSolverFP.run_exact _,hsol]
  have read : LaxCertificateDecoder.readCertificate _ _ (Lax109476Proofs.RamUniformSolver.solve (encodeProgram Q))=some cert := by
    rw [hsol,LaxCertificateDecoder.readCertificate_encode]
  have tag (t : ℕ) (xs : List ℕ) (ht : t≤2) : BoundedLaxFieldsFP.get 0 (chunk (t::xs))=t := by
    apply BoundedLaxFieldsFP.get_agrees 0 (t::xs)
    simp [chunk,BooleanWordCodecsTM2.encodeSymbols_length,Lax759944.BinaryWordEncoding.encode,
      Lax759944.BinaryWordEncoding.encodeNat]
    omega
  unfold sample
  rw [out]
  cases cert with
  | optimal x y =>
    have zero : BoundedLaxFieldsFP.get 0 raw=0 := tag 0 _ (by decide)
    rw [if_pos zero]
    have hh (j : Fin d) : shifted low (child (pair z raw) j)=rat (lo j + x j) := by
      have h := OptimalPrimalWordFP.read_correct x y j (fun u=> (pairSnd u).length)
        (fun u=>pairSnd (pairFst u)) (child (pair z raw) j) (by simp [child]) (by simp [child,raw])
      unfold shifted
      rw [h]
      simp only [child,pairFst_pair,pairSnd_pair,List.length_replicate]
      change run .add (low (child z j)) (rat (x j))=_
      rw [hl,run_rat]; rfl
    rw [OptimalPrimalWordFP.emit_vector (fun p => c (pairFst p)) (shifted low) (pair z raw)
      (fun j=>lo j+x j) (by simpa using hc) hh]
    simp only [BoxedOmittedLP.reply,←show Q=BoxedOmittedLP.program rows from rfl,read,Option.getD_some]
  | infeasible y =>
    have ht : BoundedLaxFieldsFP.get 0 raw=1 := tag 1 _ (by decide)
    simp only [ht,one_ne_zero,ite_false,BoxedOmittedLP.reply,←show Q=BoxedOmittedLP.program rows from rfl,read,Option.getD_none]
    exact OptimalPrimalWordFP.emit_vector c low z lo hc hl
  | unbounded x u =>
    have ht : BoundedLaxFieldsFP.get 0 raw=2 := tag 2 _ (by decide)
    simp only [ht,show ¬ 2=0 by decide,ite_false,BoxedOmittedLP.reply,←show Q=BoxedOmittedLP.program rows from rfl,read,Option.getD_none]
    exact OptimalPrimalWordFP.emit_vector c low z lo hc hl
end FairDivision.FE.MixedManna.GridSampleWord
