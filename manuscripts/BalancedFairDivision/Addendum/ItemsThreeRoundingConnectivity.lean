import BalancedFairDivision.Addendum.ItemsThreeLowerCredit
import BalancedFairDivision.Addendum.ItemsThreeRoundingShelling

/-! Connectivity for every ordered column list of the equal-length cake source. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeRoundingConnectivity

open ItemsThreeModel ItemsThreePoolRealization ItemsThreeLowerCredit ItemsThreeRoundingShelling
open FairDivision.Topology.NerveConnectivity

/-- A column list with one or two occurrences of each position has an
`(n-1)`-connected rounding complex at the manuscript's stock and credit budget. -/
theorem ordered_rounding_connected {n m columns : ℕ} (hn : 2 ≤ n) (hm : n < m)
    (label : Fin columns → Fin n)
    (hlabel : ∀ s, 1 ≤ (Finset.univ.filter (fun c => label c = s)).card ∧
      (Finset.univ.filter (fun c => label c = s)).card ≤ 2) :
    NullConnectedSpace (n - 1)
      (PoolPoint (OrderedRounding m (upperSize n m - 1) (n * upperSize n m - m) label)) := by
  exact ordered_rounding_connected_of_lower hn (stock_relations hn hm).2.1 label
    (lowerCreditComplex_nullConnected hn hm label hlabel)

end FairDivision.BF.Addendum.ItemsThreeRoundingConnectivity
