import Algorithms.Complexity.Kuhn.WordPrograms.KuhnMeshFrame
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnBitPayload
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnPointerPrograms
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.WordPrograms.SpernerKuhnCandidateAttemptTM2
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP

/-! Run the purely geometric candidate command on one raw local slot. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCandidateWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open FiniteTM2 FiniteNaturalWordFP Hardness.LiteralBitEmitterRAM CRNT.Analysis.SpernerN
open Lax759944.BinaryWordEncoding

abbrev W := List Bool

def frame (z : W) := pairFst (pairFst z)
def state (z : W) := pairSnd (pairFst z)
def slot (z : W) := (pairSnd z).length

noncomputable def prepare (z : W) := block [KuhnMeshFrame.dim (frame z)] ++ KuhnMeshFrame.mesh (frame z) ++
  block [slot z] ++ KuhnBitPayload.payload (state z)

private theorem prepare_fp : prepare ∈ FP := by
  have first := Cobham.fstBlock_mem_FP
  have second := Cobham.sndBlock_mem_FP
  have source : frame ∈ FP := mem_FP_comp first first
  have data : state ∈ FP := mem_FP_comp first second
  have index : UnaryFn slot := UnaryFn.length second
  have dim : (fun z => block [KuhnMeshFrame.dim (frame z)]) ∈ FP :=
    BoundedLaxFieldsFP.field_fp (KuhnMeshFrame.dim_unary.comp source)
  have ord : (fun z => block [slot z]) ∈ FP := BoundedLaxFieldsFP.field_fp index
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP dim
    (mem_FP_comp (g := KuhnMeshFrame.mesh) source KuhnMeshFrame.mesh_fp)) ord)
    (mem_FP_comp (g := KuhnBitPayload.payload) data KuhnBitPayload.physical)

private theorem prepare_exact {d q : ℕ} (source vertex : W) (width : vertex.length = kuhnNestedWordBits d q)
    (k : ℕ) :
    prepare (child (pair (KuhnMeshFrame.pack source d q) vertex) k) =
      block (SpernerKuhnCandidateAttemptRAM.inputWords ⟨d,q,eolWordOfList vertex width,k⟩) := by
  simp only [prepare,frame,state,slot,child,pairFst_pair,pairSnd_pair,List.length_replicate,
    KuhnMeshFrame.dim_pack,KuhnMeshFrame.mesh_pack,KuhnBitPayload.exact_payload,
    SpernerKuhnCandidateAttemptRAM.inputWords,eolWordToList_ofList]
  simp [block,BooleanWordCodecsTM2.encodeSymbols,encode,List.flatMap_append]

private theorem reply_exact {d q : ℕ} (vertex : W) (width : vertex.length = kuhnNestedWordBits d q)
    (k : ℕ) : SpernerKuhnCandidateAttemptRAM.outputWords ⟨d,q,eolWordOfList vertex width,k⟩ =
      BooleanWordCodecsTM2.naturalBits
        (match (kuhnRecursiveStateFromList? d q vertex).bind (fun s => (kuhnRawLocalCandidates s)[k]?.join) with
         | none => [false]
         | some s => true :: kuhnRecursiveStateToList s) := by
  simp only [SpernerKuhnCandidateAttemptRAM.outputWords,SpernerKuhnCandidateAttemptRAM.result,
    SpernerKuhnCandidateAttemptRAM.parsed,eolWordToList_ofList,SpernerKuhnCandidateAttemptRAM.target_eq_raw]
  cases (kuhnRecursiveStateFromList? d q vertex).bind (fun s => (kuhnRawLocalCandidates s)[k]?.join) <;> rfl

noncomputable def computer : FiniteComputer
    (fun a => encode (SpernerKuhnCandidateAttemptRAM.inputWords a)) encode
    SpernerKuhnCandidateAttemptRAM.outputWords :=
  Classical.choice SpernerKuhnCandidateAttemptTM2.finitePolytime

noncomputable def run := bitsRun computer ∘ prepare

theorem physical : run ∈ FP := by
  exact mem_FP_comp prepare_fp (bitsRun_mem_FP computer)

theorem exact_run {d q : ℕ} (source vertex : W) (width : vertex.length = kuhnNestedWordBits d q) (k : ℕ) :
    run (child (pair (KuhnMeshFrame.pack source d q) vertex) k) =
      match (kuhnRecursiveStateFromList? d q vertex).bind (fun s => (kuhnRawLocalCandidates s)[k]?.join) with
      | none => [false]
      | some s => true :: kuhnRecursiveStateToList s := by
  rw [run, Function.comp_apply, prepare_exact source vertex width k]
  exact bitsRun_agreement computer ⟨d,q,eolWordOfList vertex width,k⟩ _ (reply_exact vertex width k)

noncomputable def attempt : KuhnPointerPrograms.Attempt := ⟨run,physical,exact_run⟩

end FairDivision.FE.MixedManna.KuhnCandidateWords
