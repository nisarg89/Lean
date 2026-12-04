import LiteralWords

/-! The checked physical states imply the pair opposition lower bound. -/

set_option autoImplicit false

namespace Physical

/-- Combine the row exclusion and physical state checks using the upstream lift. -/
theorem pair_opposition_of_matches (hmatch : ∀ i j : K, i ≤ j → matchCheck i j) :
    (PairBound.numerator : ℝ) / PairBound.denominator ≤ ElectionLift.A₂ := by
  apply ElectionLift.lower_bound_of_local_interpretation weight model total_weight roworder roworder_perm
  intro i j hij
  exact ⟨firstHead i j, secondHead i j,
    (hmatch i j hij).imp (fun r s h => passes_local r i j s h)⟩

end Physical
