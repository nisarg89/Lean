import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPIntegralDominance
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignLPWitness

/-!
# Unconditional rational row-dual witness for one fixed-sign cell

The compiled multigraph-flow integrality route supplies the only premise
left open in the fixed-sign rational LP witness layer. Finite maximization
and rational LP strong duality then give one integral score-maximizing signed-
slot assignment with row multipliers whose weak inequalities remain valid on
its closed sign cell. This is mathematical existence, not polynomial runtime.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- At every compatible recorded sign and rational price, a feasible integral
score maximizer and a rational row-dual witness exist unconditionally. -/
theorem exists_spernerRecordedSlotLPWitness_and_scoreMax
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (sign : Fin m → Bool) (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (hprice : SpernerRecordedSignCompatible sign price) :
    ∃ (S : SpernerSignedSlotAssignment n m)
        (u : SpernerRecordedSlotLPRow n m → ℚ),
      SpernerRecordedSlotLPWitnessRegion
        v eps sign S alpha price u ∧
      FairDivision.Optimization.IsScoreMax
        (fun i g => (v i g : ℝ))
        (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
        (eps : ℝ) S.allocation := by
  exact exists_spernerRecordedSlotLPWitness_and_scoreMax_of_dominance
    hn v eps heps sign alpha price hprice
    (spernerRecordedSlotLP_integralDominance v alpha price eps sign)

end FairDivision.FE
