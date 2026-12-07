import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.UniformProductPreprocessorTM2
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerValuationRowsTM2
import ArithmeticPrograms.Rational.RationalWordInputsFP

/-! Product denominator scaling and the original certified perturbation radius on arbitrary grouped original files. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.OrdinaryProductWords
open Complexity FairDivision.Optimization FiniteNaturalWordFP RationalWordOpsFP
open Lax109476Proofs.WordDecoding Lax109476.RationalEncoding
abbrev W := List Bool
abbrev Input := UniformProductPreprocessorRAM.Input
def scaled (a : Input) := fixedAgentProductScaledValues a.values
def radius (a : Input) := fixedAgentEtaQ a.n a.m (rationalTableValueBound (scaled a))
noncomputable def product := symbolRun (Classical.choice UniformProductPreprocessorTM2.finitePolytime)
noncomputable def rows := symbolRun (Classical.choice SpernerValuationRowsTM2.finitePolytime)
def scaledPlan : NaturalWordFrame.Plan := [.emitSlice (.literal 0) (.sub .length (.literal 3))]
noncomputable def scaledRows (z : W) := rows (NaturalWordFrame.source scaledPlan (product z))
theorem physical : product∈FP ∧ rows∈FP ∧ scaledRows∈FP := by
  have h1 : product∈FP := symbolRun_mem_FP _
  have h2 : rows∈FP := symbolRun_mem_FP _
  exact ⟨h1,h2,mem_FP_comp (mem_FP_comp h1 (NaturalWordFrame.source_mem_FP _)) h2⟩

theorem ordinary (a : Input) :
    product (block (UniformProductPreprocessorRAM.inputWords a))=block
      (SpernerValuationRowsTM2.inputWords ⟨a.n,a.m,scaled a⟩++encodeRational (radius a)) := by
  apply (symbolRun_agreement _ a).trans
  apply congrArg block
  have h : fixedAgentProductCenter a.values=fixedAgentFlatRationalValues (scaled a) := by
    funext t
    exact (fixedAgentProductScaledValues_eq_integer a.values _ _).symm
  simp [UniformProductPreprocessorRAM.outputWords,fixedAgentProductPreprocessorOutputWords,
    sparseFESection5OrdinaryInputWords,fixedAgentProductOrdinaryCase,UniformProductPreprocessorRAM.fixedInput,
    sparseFEOrdinaryWordTape,SpernerValuationRowsTM2.inputWords,fixedAgentValuationWordTape,h,radius,scaled,List.append_assoc]

theorem row_data (a : Input) :
    scaledRows (block (UniformProductPreprocessorRAM.inputWords a))=block ([a.n,a.m]++encodeRows (scaled a)) := by
  let q : SpernerValuationRowsTM2.Input := ⟨a.n,a.m,scaled a⟩
  let u:=SpernerValuationRowsTM2.inputWords q
  let v:=encodeRational (radius a)
  have len : v.length=3 := rfl
  have frame : NaturalWordFrame.source scaledPlan (block (u++v))=block u := by
    have h := NaturalWordFrame.source_on_words scaledPlan (u++v) (by
      simp [scaledPlan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval])
    simpa [block,scaledPlan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,len] using h
  change rows (NaturalWordFrame.source scaledPlan (product _))=_
  rw [ordinary]
  change rows (NaturalWordFrame.source scaledPlan (block (u++v)))=_
  rw [frame]
  exact symbolRun_agreement _ q

theorem original (a : SpernerValuationRowsTM2.Input) :
    rows (block (SpernerValuationRowsTM2.inputWords a))=block ([a.n,a.m]++encodeRows a.values) := symbolRun_agreement _ a
end FairDivision.FE.MixedManna.OrdinaryProductWords
