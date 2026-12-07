import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicOwnerParserTM2
import ArithmeticPrograms.Machines.FPWordPredicates

/-! Costed canonical owner validation and valued-owner field extraction shared by the two allocation problems. -/
set_option autoImplicit false
namespace FairDivision.FE.SpernerPublicFNP
open FairDivision.FE FairDivision.Optimization Complexity Complexity.Tactic.PolyTime
open SpernerPublicAllocationRelation BooleanWordCodecsTM2
open SpernerKuhnPublicFPCodecs Lax759944.BinaryWordEncoding

abbrev Word:=List Bool

def ownerValid (z:Word):Prop:=
  (SpernerPublicOwnerParserTM2.run z).take (numberCode 1).length=numberCode 1

noncomputable def ownerRows (z:Word):Word:=
  (SpernerPublicOwnerParserTM2.run z).drop (numberCode 1).length

theorem ownerValid_pred : FPPred ownerValid:=FPWordPredicates.wordEq
  (take_mem_FP SpernerPublicOwnerParserTM2.run_mem_FP (UnaryFn.const (numberCode 1).length))
  (constFn_mem_FP (numberCode 1))

theorem ownerRows_mem_FP : ownerRows∈FP:=
  drop_mem_FP SpernerPublicOwnerParserTM2.run_mem_FP (UnaryFn.const (numberCode 1).length)

theorem ownerValid_on_source (a:Instance) (answer:Word) :
    ownerValid (pair (source a) answer) ↔
      ∃ A:Allocation a.n a.m,answer=allocationBits A := by
  have hr := SpernerPublicOwnerParserTM2.run_on_input ⟨a,answer⟩
  have hp := SpernerPublicOwnerParser.passed_iff ⟨a,answer⟩
  change ownerValid (pair (source a) answer) ↔
    SpernerPublicOwnerParser.accepted ⟨a,answer⟩
  rw [←hp]
  unfold ownerValid
  rw [hr]
  cases hPass:SpernerPublicOwnerParser.passed a.n a.m
      (SpernerPublicOwnerParser.scan a.n a.m answer) with
  | false =>
      simp [SpernerPublicOwnerParserTM2.outputWords,SpernerPublicOwnerParserTM2.state,
        hPass,numberCode_eq,encodeSymbols,encode,encodeNat,symbolBits]
  | true =>
      simp [SpernerPublicOwnerParserTM2.outputWords,SpernerPublicOwnerParserTM2.state,
        hPass,numberCode_eq,encodeSymbols,encode,List.flatMap_append,
        encodeNat,symbolBits,List.take_append]

theorem ownerRows_on_code (a:Instance) (A:Allocation a.n a.m) :
    ownerRows (pair (source a) (allocationBits A))=
      encodeSymbols (encode ([a.n,a.m]++Lax109476Proofs.WordDecoding.encodeRows a.values++
        rationalParetoOwnerWords A)) := by
  rw [ownerRows,SpernerPublicOwnerParserTM2.run_on_input ⟨a,allocationBits A⟩,
    SpernerPublicOwnerParserTM2.outputWords_on_code]
  simp [numberCode_eq,encodeSymbols,encode,List.flatMap_append,List.append_assoc]

end FairDivision.FE.SpernerPublicFNP
