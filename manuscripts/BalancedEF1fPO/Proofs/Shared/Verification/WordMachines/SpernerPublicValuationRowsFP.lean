import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicRationalReaderTM2
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerValuationRowsTM2
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import Complexitylib.Interop.Mathlib.TM2.FP

/-!
# Ordinary public rational file to literal interleaved valuation rows

A short specialization of the existing actual rectangular reader and
actual grouped-to-interleaved writer. This facade gives the intrinsic FNP
verifier the same `[n,m] ++ encodeRows values` source as the residual and
Pareto machines, without another parser or duplicated RAM proof.
Source writing only.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicValuationRowsFP

open FairDivision.FE FairDivision.Optimization FiniteTM2
open BooleanWordCodecsTM2 Lax759944.BinaryWordEncoding

abbrev Input:=SpernerPublicAllocationRelation.Instance

def rowsInput (a : Input) : SpernerValuationRowsTM2.Input:=⟨a.n,a.m,a.values⟩
def outputWords (a : Input):=SpernerValuationRowsTM2.outputWords (rowsInput a)

theorem finitePolytime : FinitePolytime SpernerPublicAllocationRelation.source encode outputWords := by
  have hRead : FinitePolytime SpernerPublicAllocationRelation.source
      (fun a : SpernerValuationRowsTM2.Input=>encode (SpernerValuationRowsTM2.inputWords a)) rowsInput :=
    PolytimeDomainTransport.finiteChangeOutput SpernerPublicRationalReaderTM2.finitePolytime
      (fun _=>rfl)
  have hRows:=TM2HeterogeneousComposition.finite_comp hRead SpernerValuationRowsTM2.finitePolytime
  exact PolytimeDomainTransport.finiteChangeOutput hRows (fun _=>rfl)

noncomputable def computer:=Classical.choice finitePolytime
noncomputable def run (input : List Bool):List Bool:=
  encodeSymbols (FiniteTM2Totalization.total computer input)

theorem run_finitePolytime : FinitePolytime (id : List Bool→List Bool) id run:=
  TM2HeterogeneousComposition.finite_comp
    (FiniteTM2Totalization.total_finitePolytime computer) encodeSymbols_finitePolytime

theorem run_mem_FP : run∈Complexity.FP := by
  obtain ⟨M⟩:=run_finitePolytime
  letI : ∀ k,Fintype (M.tm.Γ k):=M.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP M.toTM2ComputableInPolyTime

theorem run_on_source (a : Input) : run (SpernerPublicAllocationRelation.source a)=
    encodeSymbols (encode ([a.n,a.m]++Lax109476Proofs.WordDecoding.encodeRows a.values)) := by
  simp [run,FiniteTM2Totalization.total_agreement,outputWords,rowsInput,
    SpernerValuationRowsTM2.outputWords]

end FairDivision.FE.SpernerPublicValuationRowsFP
