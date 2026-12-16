import SantaClaus.Hardness.ListMachine
import SantaClaus.Hardness.GroupingCore
import SantaClaus.Gap.Master

/-! Grouped reductions with one uniform constructor for every admissible budget. -/
noncomputable section
namespace SantaClaus

-- uses: gapConstruction GroupingCore.combine GroupingCore.equality
theorem groupingEquality :
    ∃ (M : Machine) (C₀ C : ℕ), 0 < C₀ ∧ 0 < C ∧
      ∀ s : Source, EqualityMachine.Admissible s → ∀ t : ℕ, 1 ≤ t → t ≤ s.k →
      (∀ H : ℕ, C₀ * max (s.x / t) ((t : ℝ) ^ s.a) ≤ H →
        GroupingRun M C s t H H) ∧
      ((t : ℝ) ^ (s.a + 1) ≤ s.x →
        GroupingRun M C s t ⌈(C₀ : ℝ) * s.x / t⌉₊ (s.x / t)) := by
  exact GroupingCore.combine GroupingCore.equality gapConstruction

-- uses: gapConstruction GroupingCore.combine ListMachine.uniform
theorem grouping (B : ℕ) :
    ∃ (M : Machine) (C₀ C : ℕ), 0 < C₀ ∧ 0 < C ∧
      ∀ s : Source, s.bounded B → ∀ t : ℕ, 1 ≤ t → t ≤ s.k →
      (∀ H : ℕ, C₀ * max (s.x / t) ((t : ℝ) ^ s.a) ≤ H →
        GroupingRun M C s t H H) ∧
      ((t : ℝ) ^ (s.a + 1) ≤ s.x →
        GroupingRun M C s t ⌈(C₀ : ℝ) * s.x / t⌉₊ (s.x / t)) := by
  exact GroupingCore.combine (ListMachine.uniform B) gapConstruction

end SantaClaus
