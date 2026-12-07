import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedFractionalWitness
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedScoreWords
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP

/-! The actual supported-allocation LP, called with the literal valuation, mass and computed maximizer mask. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FairDivision.FE.MixedManna.IndexedSupportedCall
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization UniformLaxProgramFP RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding IndexedScoreWords
abbrev W := List Bool
noncomputable def bit (z : W) := by classical exact if best z then BoundedLaxFieldsFP.field 1 else BoundedLaxFieldsFP.field 0
noncomputable def mass (z : W) := run .mul (FoldedWordLinear.natRat (items z)) (RationalWordOrderFP.inverseNat (agents z))
noncomputable def request (z : W) := raw z ++ mass z ++ emit (fun q=>agents q*items q) bit z
noncomputable def call := FiniteNaturalWordFP.symbolRun (Classical.choice DivisibleSupportedLaxActualCallTM2.finitePolytime)
noncomputable def answer (z : W) := call (request z)
theorem answer_fp : answer∈FP := by
  classical
  have hn : UnaryFn agents := (BoundedLaxFieldsFP.get_unary 0).comp Cobham.fstBlock_mem_FP
  have hm : UnaryFn items := (BoundedLaxFieldsFP.get_unary 1).comp Cobham.fstBlock_mem_FP
  have hmass : mass∈FP := run_mem_FP .mul (FoldedWordLinear.nat_fp hm) (RationalWordOrderFP.inverse_fp hn)
  have hb : bit∈FP := checks.2.ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)
  have h : request∈FP := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP Cobham.fstBlock_mem_FP hmass) (emit_fp (hn.mul hm) hb)
  exact mem_FP_comp h (FiniteNaturalWordFP.symbolRun_mem_FP _)
theorem answer_exact {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m)
    (x : ComparisonMarginColumn (p+1) 0→ℚ) :
    let q : DivisibleSupportedLaxProgram.Input :=
      ⟨p+1,a.m,by omega,hm,a.values,fun i=>x (.inl (.inl i)),comparisonPotential 0 (comparisonMarginPoint x)⟩
    answer (state a x)=block (DivisibleSupportedLaxActualCallTM2.answerWords q) := by
  classical
  let q : DivisibleSupportedLaxProgram.Input := ⟨p+1,a.m,by omega,hm,a.values,fun i=>x (.inl (.inl i)),comparisonPotential 0 (comparisonMarginPoint x)⟩
  let z := state a x
  have hn : agents z=p+1 := by simpa [z,state,agents,raw,IndexedMiddleWord.instanceOf] using (ComparisonRawInput.dims (IndexedMiddleWord.instanceOf a) hm).1
  have hg : items z=a.m := by simpa [z,state,items,raw,IndexedMiddleWord.instanceOf] using (ComparisonRawInput.dims (IndexedMiddleWord.instanceOf a) hm).2
  have mb : mass z=rat (DivisibleSupportedLaxProgram.mass q) := by
    rw [mass,hn,hg,FoldedWordLinear.nat_word,RationalWordOrderFP.inverse_exact (Nat.zero_lt_succ p),run_rat]
    rfl
  let mark (k : Fin ((p+1)*a.m)) : ℕ := if IsRationalMaximizer q.values q.beta q.zeta (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 then 1 else 0
  have markAt (k : Fin ((p+1)*a.m)) : bit (child z k)=BoundedLaxFieldsFP.field (mark k) := by
    obtain ⟨⟨i,g⟩,rfl⟩ := finProdFinEquiv.surjective k
    have h := best_exact a hm x i g
    unfold bit
    change (if best (child (state a x) (finProdFinEquiv (i,g)).val) then _ else _)=_
    rw [if_congr h rfl rfl]
    unfold mark
    rw [Equiv.symm_apply_apply]
    by_cases hmax : IsRationalMaximizer q.values q.beta q.zeta i g <;>
      change (if IsRationalMaximizer q.values q.beta q.zeta i g then _ else _) = _ <;> simp [hmax]
  have bank : emit (fun q=>agents q*items q) bit z=block (List.ofFn mark) := by
    have gather (words : List ℕ) : words.flatMap BoundedLaxFieldsFP.field=block words := by
      induction words with
      | nil => rfl
      | cons i l ih =>
        rw [List.flatMap_cons,ih]
        simp [block,BoundedLaxFieldsFP.field,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]
    rw [←gather,emit,hn,hg,List.flatMap_def,List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hk : i<(p+1)*a.m := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact markAt ⟨i,hk⟩
  have req : request z=block (DivisibleSupportedLaxActualCallTM2.inputWords q) := by
    rw [request,mb,bank]
    have hraw : raw z = ComparisonRawInput.raw (IndexedMiddleWord.instanceOf a) := by simp [z,raw,state]
    rw [hraw]
    change block (DivisibleUniformRuntime.words (IndexedMiddleWord.instanceOf a)) ++ rat (DivisibleSupportedLaxProgram.mass q) ++ block (List.ofFn mark)=_
    simp [q,mark,DivisibleSupportedLaxActualCallTM2.inputWords,DivisibleSupportedLaxProgram.words,DivisibleSupportedLaxProgram.mask,
      DivisibleSupportedLaxProgram.columnCode,DivisibleUniformRuntime.words,DivisibleFixedAgentSeedTM2.words,IndexedMiddleWord.instanceOf,
      rat,block,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append,List.append_assoc]
    rfl
  change call (request z)=block (DivisibleSupportedLaxActualCallTM2.answerWords q)
  rw [req]
  exact FiniteNaturalWordFP.symbolRun_agreement _ q
end FairDivision.FE.MixedManna.IndexedSupportedCall
