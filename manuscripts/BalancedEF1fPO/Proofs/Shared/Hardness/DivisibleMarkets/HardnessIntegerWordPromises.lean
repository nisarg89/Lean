import ArithmeticPrograms.Rational.RationalTableReconstruction

/-!
# Semantic integer-word promises for the public FE targets

These two definitions describe the literal valuation input and its finite
integer alphabet. They are shared by the public relations and the actual
source-producer theorems without importing either source machine.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedPublicSourcePromises

/-- Intrinsic public promise for the positive integer target instance.
The three values are row-specific; the fixed outer levels are common. -/
def PositiveIntegerThreeValueWord (T : ℕ) (word : List Bool) : Prop :=
  ∃ A M : ℕ, 0 < A ∧ A ∣ M ∧
    ∃ v : Fin A → Fin M → ℤ,
      word = FairDivision.FE.rationalInstanceBits (fun i g => (v i g : ℚ)) ∧
      (∀ i g, ((2 * T : ℕ) : ℤ) ≤ v i g ∧ v i g ≤ ((4 * T : ℕ) : ℤ)) ∧
      ∀ i, ∃ r : Fin (2 * T + 1), ∀ g,
        v i g = ((2 * T : ℕ) : ℤ) ∨
        v i g = ((2 * T + r.val : ℕ) : ℤ) ∨
        v i g = ((4 * T : ℕ) : ℤ)

/-- The chore instance writes negative utilities. Fairness uses their
positive costs, as in the four physical target search predicates. -/
def NegativeIntegerThreeValueWord (T : ℕ) (word : List Bool) : Prop :=
  ∃ A M : ℕ, 0 < A ∧ A ∣ M ∧
    ∃ v : Fin A → Fin M → ℤ,
      word = FairDivision.FE.rationalInstanceBits (fun i g => (v i g : ℚ)) ∧
      (∀ i g, -((4 * T : ℕ) : ℤ) ≤ v i g ∧ v i g ≤ -((2 * T : ℕ) : ℤ)) ∧
      ∀ i, ∃ r : Fin (2 * T + 1), ∀ g,
        v i g = -((4 * T : ℕ) : ℤ) ∨
        v i g = (r.val : ℤ) - (4 * T : ℕ) ∨
        v i g = -((2 * T : ℕ) : ℤ)

end FairDivision.FE.Hardness.ExpandedPublicSourcePromises
