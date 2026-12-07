import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPreparePolytime
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import ArithmeticPrograms.Rational.RationalWordOpsFP

/-! Binary input and output of the actual second, active-set equality LP writer. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.PreparedKKTWords
open FairDivision.Optimization Complexity RationalWordOpsFP FiniteNaturalWordFP
open Lax759944.BinaryWordEncoding
noncomputable def machine : FiniteTM2.FiniteComputer (fun xs : List ℕ=>encode (id xs)) encode spernerQPPaddedKKTPrepareWords :=
  Classical.choice SpernerQPPaddedKKTPreparePolytime.prepareWords_finiteTuringPolytime
noncomputable def prepare := symbolRun machine
theorem prepare_fp : prepare∈FP := by
  exact symbolRun_mem_FP machine
theorem prepare_exact (q : SpernerQPPaddedKKTQuery) : prepare (block q.encode)=block q.programWords := by
  have h := symbolRun_agreement machine q.encode
  rw [spernerQPPaddedKKTPrepareWords_encode] at h
  exact h
end FairDivision.FE.MixedManna.PreparedKKTWords
