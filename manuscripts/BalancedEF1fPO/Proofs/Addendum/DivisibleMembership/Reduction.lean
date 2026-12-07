import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.ActualGridOracle
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchReadback
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Verifier
import GameTheoryComplexity.PPAD.Defs

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open GameTheory.Complexity GameTheory.Complexity.Backend

theorem balanced_divisible_ef_po_reduction :
    ∃ cap : Polynomial ℕ, (∀ length, length ≤ cap.eval length) ∧
      Nonempty (SearchReduction (balancedDivisibleRelationWith cap.eval) rawEndOfLineRelation) := by
  exact bounded_divisible_reduction_of_grid (actualGridOracleOf BranchWords.programWord_exact)

theorem balanced_divisible_ef_po_mem_PPAD :
    ∃ cap : Polynomial ℕ, (∀ length, length ≤ cap.eval length) ∧
      balancedDivisibleRelationWith cap.eval ∈ PPAD := by
  obtain ⟨cap, hcap, hreduce⟩ := balanced_divisible_ef_po_reduction
  exact ⟨cap, hcap, balanced_divisible_ef_po_relation_with_mem_FNP cap hcap, hreduce⟩

end FairDivision.FE.MixedManna.DivisibleMembership
