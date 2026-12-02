import BalancedFairDivision.Addendum.ThreeAgentRoundingClassification

/-! The Boolean edge test is exactly distinctness and one-closeness. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open ThreeAgentRoundingClassification

theorem edge_iff {l : ℕ} (a b : Assignment l) :
    edge a b = true ↔ a ≠ b ∧ ThreeAgentRoundingClassification.oneClose a b = true := by
  have hEqual : ((List.finRange l).all fun i => a i == b i) = true ↔ a = b := by
    simp [List.all_eq_true, funext_iff]
  change (!(List.finRange l).all (fun i => a i == b i) &&
    ThreeAgentRoundingClassification.oneClose a b) = true ↔ _
  have hNot (c : Bool) : (!c) = true ↔ ¬ c = true := by cases c <;> decide
  simp only [Bool.and_eq_true, hNot, hEqual]

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
