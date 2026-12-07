import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDescriptor
import ArithmeticPrograms.LinearProgramming.LaxProgramFlatDataHeight
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Rational height of the exact source-column LP

The column LP has ternary literals and four families of bank data:
retained allocation entries, source prices, precomputed row price
caps, and the total surplus budget.  This theorem supplies the
rational height premise for the generic exact LP serializer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

/-- One positive bound for literals and all source-bank families. -/
def queryHeight (HY HQ HC HB : ℕ) : ℕ :=
  max (max HY HQ) (max HC HB) + 1

private theorem literal_height (HY HQ HC HB : ℕ) :
    Height (0 : ℚ) (queryHeight HY HQ HC HB) ∧
    Height (1 : ℚ) (queryHeight HY HQ HC HB) ∧
    Height (-1 : ℚ) (queryHeight HY HQ HC HB) := by
  have hzero :
      Height (0 : ℚ) (queryHeight HY HQ HC HB) :=
    height_mono 0 height_zero (by
      dsimp [queryHeight]
      omega)
  have hone :
      Height (1 : ℚ) (queryHeight HY HQ HC HB) :=
    height_nat 1 (queryHeight HY HQ HC HB)
      (by dsimp [queryHeight]; omega)
      (by dsimp [queryHeight]; omega)
  exact ⟨hzero, hone,
    height_neg 1 (queryHeight HY HQ HC HB) hone⟩

/-- Every column-LP matrix coefficient meets the same height. -/
theorem matrix_height {n HY HQ HC HB : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (hq : ∀ g, Height (q g) HQ)
    (r : Constraint n) (v : Variable n) :
    Height (matrix allowed q r v)
      (queryHeight HY HQ HC HB) := by
  obtain ⟨hzero, hone, hminus⟩ :=
    literal_height HY HQ HC HB
  have hq' : ∀ g,
      Height (q g) (queryHeight HY HQ HC HB) := by
    intro g
    exact height_mono (q g) (hq g)
      (by dsimp [queryHeight]; omega)
  cases r with
  | inl left =>
      cases left with
      | inl col =>
          rcases col with ⟨g, sign⟩
          cases v with
          | inl ig =>
              rcases ig with ⟨i, h⟩
              simp only [matrix, entryCoefficient]
              split_ifs <;> assumption
          | inr i =>
              simpa [matrix, surplusCoefficient] using hzero
      | inr entry =>
          rcases entry with ⟨ig, kind⟩
          rcases ig with ⟨i, g⟩
          cases v with
          | inl jh =>
              rcases jh with ⟨j, h⟩
              simp only [matrix, entryCoefficient]
              split_ifs <;> assumption
          | inr i =>
              simpa [matrix, surplusCoefficient] using hzero
  | inr right =>
      cases right with
      | inl row =>
          rcases row with ⟨i, kind⟩
          cases v with
          | inl jg =>
              rcases jg with ⟨j, g⟩
              simp only [matrix, entryCoefficient]
              split_ifs <;> first | assumption | exact hq' g
          | inr j =>
              simp only [matrix, surplusCoefficient]
              split_ifs <;> assumption
      | inr one =>
          cases v with
          | inl ig =>
              simpa [matrix, entryCoefficient] using hzero
          | inr i =>
              simpa [matrix, surplusCoefficient] using hone

/-- Every right-side datum is one of the four bounded bank families
or a literal. -/
theorem bound_height {n HY HQ HC HB : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (hcap : ∀ i, Height (rowPriceCap Y q M i) HC)
    (hbudget : Height (surplusBudget Y q) HB)
    (r : Constraint n) :
    Height (bound Y q M r)
      (queryHeight HY HQ HC HB) := by
  obtain ⟨hzero, hone, hminus⟩ :=
    literal_height HY HQ HC HB
  cases r with
  | inl left =>
      cases left with
      | inl col =>
          rcases col with ⟨g, sign⟩
          simp only [bound]
          split_ifs <;> assumption
      | inr entry =>
          rcases entry with ⟨ig, kind⟩
          rcases ig with ⟨i, g⟩
          have hpos : Height (Y i g) (queryHeight HY HQ HC HB) :=
            height_mono (Y i g) (hY i g)
              (by dsimp [queryHeight]; omega)
          have hneg := height_neg (Y i g)
            (queryHeight HY HQ HC HB) hpos
          simp only [bound]
          split_ifs <;> assumption
  | inr right =>
      cases right with
      | inl row =>
          rcases row with ⟨i, kind⟩
          have hcap' : Height (rowPriceCap Y q M i) (queryHeight HY HQ HC HB) :=
            height_mono (rowPriceCap Y q M i)
              (hcap i)
              (by dsimp [queryHeight]; omega)
          simp only [bound]
          split_ifs
          · exact hone
          · simpa [rowPriceCap] using hcap'
      | inr one =>
          simpa [bound] using
            height_mono (surplusBudget Y q)
              hbudget
              (by dsimp [queryHeight]; omega)

/-- The flat exact LP request satisfies the generic serializer's
rational-height contract. -/
theorem program_height {n HY HQ HC HB : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ)
    (hcap : ∀ i, Height (rowPriceCap Y q M i) HC)
    (hbudget : Height (surplusBudget Y q) HB) :
    ∀ z ∈ flatProgramData (program allowed Y q M),
      Height z (queryHeight HY HQ HC HB) := by
  apply flatProgramData_height
  · intro i j
    let r := (rowEquiv n).symm i
    let v := (varEquiv n).symm j
    simpa [program] using
      matrix_height (HY := HY) (HC := HC)
        (HB := HB) allowed q hq r v
  · intro i
    let r := (rowEquiv n).symm i
    simpa [program] using
      bound_height (HY := HY) (HQ := HQ)
        (HC := HC) (HB := HB)
        Y q M hY hcap hbudget r
  · intro j
    simpa [program] using
      (literal_height HY HQ HC HB).1

end SourceColumnLP
end FairDivision.FE.Hardness
