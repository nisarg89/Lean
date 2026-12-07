import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessEndOfLineDivisiblePublicFP
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.HardnessBridge
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Reduction

/-! Addendum Theorem 5 for signed rational balanced allocations and the square hardness cases. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Hardness

open GameTheory.Complexity GameTheory.Complexity.Backend
open FairDivision.FE.Hardness
open FairDivision.FE.Hardness.DivisiblePublicRelations

/-- Exact balanced EF and PO for signed rational divisible valuations is
PPAD-complete over the general rectangular input encoding. -/
theorem balanced_divisible_ef_po_ppad_complete :
    ∃ cap : Polynomial ℕ, (∀ length, length ≤ cap.eval length) ∧
      PPADComplete (DivisibleMembership.balancedDivisibleRelationWith cap.eval) := by
  obtain ⟨cap, hcap, hmem⟩ := DivisibleMembership.balanced_divisible_ef_po_mem_PPAD
  let exactUpstream := DivisibleMembership.exactReductionOfGoods cap.eval
    (fairnessError_pos EndOfLineDivisiblePublicFP.targetError_pos).le
    (EndOfLineDivisiblePublicFP.reduction false)
    (fun input => ⟨EndOfLineDivisiblePublicFP.source_square false input,
      (EndOfLineDivisiblePublicFP.source_promises input).1⟩)
  refine ⟨cap, hcap, hmem, ?_⟩
  intro R hR
  obtain ⟨upstream⟩ := endOfLineRelation_PPADHard R hR
  exact ⟨upstream.trans exactUpstream⟩

/-- The error and finite integer alphabet are uniform in the market size and
shared by the goods and chores conclusions. The public relations require exact
Pareto optimality among real doubly stochastic matrices. -/
theorem divisible_three_value_hardness :
    ∃ ε : ℝ, ∃ T : ℕ, 0 < ε ∧ 0 < T ∧
      PPADHard (publicGoodsEF T ε) ∧ PPADHard (publicChoresEF T ε) :=
  EndOfLineDivisiblePublicFP.divisible_public_goods_and_chores_PPADHard

end FairDivision.FE.MixedManna.Hardness
