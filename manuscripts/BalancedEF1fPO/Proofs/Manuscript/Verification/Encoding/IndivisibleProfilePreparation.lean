import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Perturbation.KroneckerProfileWords
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.OrdinaryPerturbationData
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedMiddleWord

/-! Original-grouped input to the real perturbed or unchanged face-search table on the charged reservoir. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndivisibleProfilePreparation
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open OrdinaryProductWords Lax109476Proofs.WordDecoding
abbrev W := List Bool
def input {n m : ℕ} (v : Fin n→Fin m→ℚ) (pad : W) := pair (block (n::fixedAgentValuationWordTape v)) pad
noncomputable def orig (z : W) := rows (pairFst z)
noncomputable def scale (z : W) := 2+2*(pairFst z).length+(product (pairFst z)).length
noncomputable def modified (z : W) := KroneckerProfileWords.output
  (KroneckerProfileWords.source (scaledRows (pairFst z)) (scale z) (pairSnd z))
noncomputable def scan (z : W) := if get 1 (orig z)<get 0 (orig z) then orig z else modified z
theorem physical : orig∈FP ∧ scan∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have o : orig∈FP := mem_FP_comp f OrdinaryProductWords.physical.2.1
  have s : UnaryFn scale:=((UnaryFn.const 2).add ((UnaryFn.const 2).mul (UnaryFn.length f))).add
    (UnaryFn.length (mem_FP_comp f OrdinaryProductWords.physical.1))
  have hs : (fun z=>scaledRows (pairFst z))∈FP := mem_FP_comp (f:=pairFst) (g:=scaledRows) f OrdinaryProductWords.physical.2.2
  have mod : modified∈FP := mem_FP_comp (mem_FP_pair hs
    (mem_FP_pair s.mem_FP Cobham.sndBlock_mem_FP)) KroneckerProfileWords.output_fp
  exact ⟨o,(FPPred.lt ((get_unary 1).comp o) ((get_unary 0).comp o)).ite_mem_FP o mod⟩
theorem original {n m : ℕ} (v : Fin n→Fin m→ℚ) (pad : W) :
    orig (input v pad)=block ([n,m]++encodeRows v) := by
  simp only [orig,input,pairFst_pair]
  exact OrdinaryProductWords.original ⟨n,m,v⟩
theorem few {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : m<n) (v : Fin n→Fin m→ℚ) (pad : W) :
    scan (input v pad)=block ([n,m]++encodeRows v) := by
  let I : DivisibleUniformRuntime.Input := ⟨n,hn,⟨m,v⟩⟩
  have dim:=ComparisonRawInput.dims I hm
  have orig':orig (input v pad)=ComparisonRawInput.raw I := original v pad
  have hI : I.table.m < I.n := h
  simp only [scan,orig',dim.1,dim.2,if_pos hI]
  rfl
theorem many (u : UniformProductPreprocessorRAM.Input) (pad : W) (room : (u.m+1)^u.n≤pad.length) :
    scan (input u.values pad)=block ([u.n,u.m]++encodeRows (OrdinaryPerturbationData.perturbed u)) := by
  let I : DivisibleUniformRuntime.Input := ⟨u.n,u.positive,⟨u.m,u.values⟩⟩
  let scaledI : DivisibleUniformRuntime.Input := ⟨u.n,u.positive,⟨u.m,scaled u⟩⟩
  let z:=input u.values pad
  have raw : orig z=ComparisonRawInput.raw I := original _ _
  have hm:=u.positive.trans_le u.enough
  have dim:=ComparisonRawInput.dims I hm
  have s : scale z = OrdinaryPerturbationData.s u := by
    have calc' := FiniteNaturalWordFP.symbolRun_agreement (Classical.choice UniformProductPreprocessorTM2.finitePolytime) u
    change product (block (UniformProductPreprocessorRAM.inputWords u))=block (UniformProductPreprocessorRAM.outputWords u) at calc'
    simp only [scale,z,input,pairFst_pair]
    change 2+2*(block (UniformProductPreprocessorRAM.inputWords u)).length+(product (block (UniformProductPreprocessorRAM.inputWords u))).length=_
    rw [calc']; rfl
  have norm : scaledRows (pairFst z)=ComparisonRawInput.raw scaledI := by
    simp only [z,input,pairFst_pair]; exact row_data u
  change (if get 1 (orig z)<get 0 (orig z) then orig z else modified z)=_
  have hnI : ¬ I.table.m < I.n := Nat.not_lt_of_ge u.enough
  rw [raw,dim.1,dim.2,if_neg hnI,modified,norm,s]
  simp only [z,input,pairSnd_pair]
  have eq (i:Fin u.n) (g:Fin u.m) : scaledI.table.values i g+
      (1/4:ℚ)^(CoarseDyadicPerturbation.precision (OrdinaryPerturbationData.s u)*RowKroneckerCode.exponent i g)=
      OrdinaryPerturbationData.perturbed u i g := by
    rw [OrdinaryPerturbationData.perturbed,CoarseDyadicPerturbation.value]
    exact congrArg (·+_) (fixedAgentProductScaledValues_eq_integer u.values i g)
  rw [KroneckerProfileWords.output_exact scaledI hm _ _ room]
  exact congrArg (fun v=>block ([u.n,u.m]++encodeRows v)) (funext fun i=>funext (eq i))
end FairDivision.FE.MixedManna.IndivisibleProfilePreparation
