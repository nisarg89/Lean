import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryQueryCosts
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Mathlib.Tactic

/-!
# Both actual source-recovery request producers in polynomial bit time

The two fixed machines read literal source utilities, the current
allocation, prices and cap metadata. They calculate every support bit,
arithmetic budget and LP coefficient, and write the exact canonical
request. Their variable-dimension resource premises are discharged by
the literal input-size and symbolic arithmetic bounds.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryQueryTM2

open RecoveryQueryExpressions
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2
open Polynomial

/-- Every physical input word, including the caller's length prefix,
fits the actual selected query base. -/
theorem inputBound (a : Input) :
    ∀ u ∈ (SourceColumnFreshQueryRAM.words a).length :: SourceColumnFreshQueryRAM.words a,
      u < base a := by
  rcases numeric a with ⟨_, hHB, hLength, hWords, _⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hLength
  · exact (hWords u hu).trans_lt hHB

theorem column_source_spec (a : Input) :
    Spec (base a)
      (fun σ => σ = initEnv (SourceColumnFreshQueryRAM.extent a)
        ((SourceColumnFreshQueryRAM.words a).length :: SourceColumnFreshQueryRAM.words a))
      SourceColumnFreshQueryRAM.program
      (fun _ τ => τ.out = SourceColumnFreshQueryRAM.queryWords a)
      (SourceColumnFreshQueryRAM.programCost a.1.market.1.agents
        (readHeight (bitSize (SourceColumnFreshQueryRAM.words a)))) := by
  rcases numeric a with ⟨hH, _, hLength, hWords, hDerived, hClassifier,
    hHeight, hCount, _⟩
  intro σ hσ
  subst σ
  exact SourceColumnFreshQueryRAM.from_initEnv a (base a)
    (readHeight (bitSize (SourceColumnFreshQueryRAM.words a)))
    hH hLength hWords hDerived hClassifier hHeight hCount

theorem correction_source_spec (a : Input) :
    Spec (base a)
      (fun σ => σ = initEnv (SupportCorrectionFreshQueryRAM.extent a)
        ((SupportCorrectionFreshQueryRAM.words a).length :: SupportCorrectionFreshQueryRAM.words a))
      SupportCorrectionFreshQueryRAM.program
      (fun _ τ => τ.out = SupportCorrectionFreshQueryRAM.queryWords a)
      (SupportCorrectionFreshQueryRAM.programCost a.1.market.1.agents
        (readHeight (bitSize (SupportCorrectionFreshQueryRAM.words a)))) := by
  rcases numeric a with ⟨hH, _, hLength, hWords, _, _, _, _, hWidth,
    hClassifier, hHeight, hCount⟩
  intro σ hσ
  subst σ
  exact SupportCorrectionFreshQueryRAM.from_initEnv a (base a)
    (readHeight (bitSize (SupportCorrectionFreshQueryRAM.words a)))
    hH hLength hWords hWidth hClassifier hHeight hCount

/-- All first-LP preparation and coefficient arithmetic are concrete
parts of this finite polynomial machine. -/
theorem column_query_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (SourceColumnFreshQueryRAM.words a))
      encode SourceColumnFreshQueryRAM.queryWords := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec
    SourceColumnFreshQueryRAM.words id SourceColumnFreshQueryRAM.queryWords
    SourceColumnFreshQueryRAM.program SourceColumnFreshQueryRAM.extent
    exponentPolynomial RecoveryQueryCosts.fullColumn.polynomial
    (fun a => SourceColumnFreshQueryRAM.programCost a.1.market.1.agents
      (readHeight (bitSize (SourceColumnFreshQueryRAM.words a))))
  · intro a
    simp [exponentPolynomial]
  · exact column_source_spec
  · exact inputBound
  · exact RecoveryQueryCosts.column_cost_le

/-- The second LP likewise includes its source-support reconstruction
and calculated `2n` surplus budget in the finite polynomial producer. -/
theorem correction_query_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (SupportCorrectionFreshQueryRAM.words a))
      encode SupportCorrectionFreshQueryRAM.queryWords := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec
    SupportCorrectionFreshQueryRAM.words id SupportCorrectionFreshQueryRAM.queryWords
    SupportCorrectionFreshQueryRAM.program SupportCorrectionFreshQueryRAM.extent
    exponentPolynomial RecoveryQueryCosts.fullCorrection.polynomial
    (fun a => SupportCorrectionFreshQueryRAM.programCost a.1.market.1.agents
      (readHeight (bitSize (SupportCorrectionFreshQueryRAM.words a))))
  · intro a
    simp [exponentPolynomial]
  · exact correction_source_spec
  · exact inputBound
  · exact RecoveryQueryCosts.correction_cost_le

end RecoveryQueryTM2
end FairDivision.FE.Hardness
