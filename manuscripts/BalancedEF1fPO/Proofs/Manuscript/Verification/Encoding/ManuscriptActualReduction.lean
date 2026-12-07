import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.ManuscriptGridWords
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptReductionParent
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.KuhnPointerAgreement
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.KuhnCandidateWords
import Algorithms.Complexity.Kuhn.CircuitWitnesses.KuhnTopWitness
import Algorithms.Complexity.Kuhn.WordPrograms.CellVertexRecovery

/-! The computed manuscript grid and retained bank implement the original PPAD relation. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace FairDivision.FE.MixedManna.ManuscriptActualReduction
open FairDivision.Optimization Complexity RationalWordOpsFP
open CRNT.Analysis.SpernerN SpernerND
open SpernerUniformIntegerPreprocessRAM (Case)
open ManuscriptGridWords (original)
open GameTheory.Complexity GameTheory.Complexity.Backend

abbrev W := List Bool

noncomputable def solver : ManuscriptReductionParent.LargeCase := by
  classical
  let A := KuhnCandidateWords.attempt
  let mesh := ManuscriptGridWords.meshScale
  let frame := ManuscriptGridWords.frame
  let colour := ManuscriptGridWords.colour
  let owners := ManuscriptGridWords.owners
  obtain ⟨hframe, hcolour, howners⟩ := ManuscriptGridWords.physical
  have frameExact := ManuscriptGridWords.exact_frame
  have grid := ManuscriptGridWords.solves
  let P := KuhnPointerAgreement.pointers A colour hcolour
  let source := KuhnCircuitWitness.circuit P ∘ frame
  let answer (z : W) := CellVertexRecovery.recover KuhnVertexWords.vertex owners
    SpernerPublicFNP.validVerdict (pair (frame (pairFst z)) (kuhnFlipSourceBit (pairSnd z)))
  have sourceFP : source ∈ FP := mem_FP_comp hframe (KuhnCircuitWitness.circuit_fp P)
  have answerFP : answer ∈ FP :=
    mem_FP_comp
      (mem_FP_pair (mem_FP_comp (f := pairFst) (g := frame) Cobham.fstBlock_mem_FP hframe)
        (mem_FP_comp (f := pairSnd) (g := kuhnFlipSourceBit)
          Cobham.sndBlock_mem_FP kuhnFlipSourceBit_mem_FP))
      (CellVertexRecovery.recover_fp KuhnVertexWords.vertex_fp howners SpernerPublicFNP.validVerdict_pred)
  refine ⟨source,sourceFP,answer,answerFP,?_⟩
  intro I y hI hEnough hy
  rcases I with ⟨n,m,hpos,values⟩
  change 1 < n at hI
  change n ≤ m at hEnough
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ d =>
      let a : Case := ⟨d+1,m,values,hEnough⟩
      let I := original a
      let input := SpernerPublicAllocationRelation.source I
      let q := mesh a
      change rawEndOfLineRelation (source input) y at hy
      change SpernerPublicAllocationRelation.relation input (answer (pair input y))
      have frameEq : frame input = KuhnMeshFrame.pack input (d+1) q := frameExact a
      obtain ⟨qpos,top,labels,accepted⟩ := grid a
      have edge : rawEndOfLineRelation (KuhnCircuitWitness.circuit P (KuhnMeshFrame.pack input (d+1) q)) y := by
        simpa only [source, Function.comp_apply, frameEq] using hy
      have transitions : ∀ w : W, w.length = kuhnNestedWordBits (d+1) q →
          P.predecessor (KuhnMeshFrame.pack input (d+1) q) w =
            (kuhnNestedColoringFromTop top).predecessorListSpec w ∧
          P.successor (KuhnMeshFrame.pack input (d+1) q) w =
            (kuhnNestedColoringFromTop top).successorListSpec w := by
        intro w hw
        exact KuhnPointerAgreement.agrees A colour hcolour input top
          (fun p => by simpa only [List.length_replicate] using congrArg List.length (labels p)) w hw
      have width : (P.ruler (KuhnMeshFrame.pack input (d+1) q)).length =
          kuhnNestedWordBits (d+1) q := by simp [P, KuhnPointerAgreement.pointers]
      obtain ⟨cell,retained,pan⟩ := KuhnTopWitness.returned top qpos P _ y width
        (fun w hw => (transitions w hw).1) (fun w hw => (transitions w hw).2) edge
      obtain ⟨k,pass⟩ := accepted cell pan
      have good : SpernerPublicFNP.validVerdict
          (pair input (owners (pair input (block (List.ofFn (cell.vertex k).1))))) :=
        (SpernerPublicFNP.validVerdict_correct I _).2 pass
      obtain ⟨_,_,pass⟩ := CellVertexRecovery.retained input (kuhnFlipSourceBit y)
        (fun k => block (List.ofFn (cell.vertex k).1)) KuhnVertexWords.vertex owners
        SpernerPublicFNP.validVerdict (by
          intro k
          rw [← retained]
          exact KuhnTopWitness.reads input cell k) ⟨k,good⟩
      apply (SpernerPublicFNP.validVerdict_correct I _).1
      simpa only [answer, pairFst_pair, pairSnd_pair, frameEq] using pass


theorem membership : SpernerPublicAllocationRelation.relation ∈ PPAD :=
  ManuscriptReductionParent.membership solver

end FairDivision.FE.MixedManna.ManuscriptActualReduction
