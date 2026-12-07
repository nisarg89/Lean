import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPIntegralAssignment
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerSlotIntegralCostDomination
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignLPGap

/-!
# Costed integrality for the recorded-sign signed-slot LP

The five-arc network integrality theorem gives a cost-dominating
integer-valued compact LP point. The integral-point decoder turns it into
one feasible signed-slot assignment with exactly the same LP cost.

This closes the mathematical integrality premise used to obtain a rational
LP dual certificate. Polynomial-time flow computation is a separate claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every feasible fractional fixed-sign slot LP point is dominated in
minimization cost by an actual recorded-sign integral slot assignment. -/
theorem spernerRecordedSlotLP_integralDominance {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool) :
    SpernerRecordedSlotLPIntegralDominance v alpha price eps sign := by
  intro x hx
  obtain ⟨y, hy, hyint, hcost⟩ :=
    exists_integral_spernerRecordedSlotLP_cost_le
      v alpha price eps sign x hx
  obtain ⟨S, hS, _, hscore⟩ :=
    exists_assignment_of_integral_spernerRecordedSlotLP
      v alpha price eps sign y hy hyint
  refine ⟨S, hS, ?_⟩
  rw [← hscore]
  exact hcost

end FairDivision.FE
