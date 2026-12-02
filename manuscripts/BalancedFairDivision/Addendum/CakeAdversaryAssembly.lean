import BalancedFairDivision.Addendum.CakeQueryModel
import FairDivision.Cake.RobertsonWebb.LedgerAdversary

/-! Compatibility names for the addendum proofs. -/

namespace FairDivision.BF.Addendum.CakeAdversaryAssembly

export FairDivision.Cake.RobertsonWebb (Legal LedgerAdversary completeOracle completeOracle_valid replay_of_legal)
namespace LedgerAdversary

export FairDivision.Cake.RobertsonWebb.LedgerAdversary (ledgerAt legal_of_ledgerAt script
  ledgerAt_of_run scripted_prefix_legal RealizesRun invalid_output_of_stop
  nontermination_of_realizesRun not_terminates_and_correct)

end LedgerAdversary

end FairDivision.BF.Addendum.CakeAdversaryAssembly
