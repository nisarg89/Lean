import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedTagArithmetic
import Mathlib.Tactic

/-!
# Finite value tags for the expanded FE market

The physical copied-market writer only needs a source cell's three-value
tag. This file expresses every expanded category by finite population
cases and the intermediate row's fixed interpolation tag. The source
market's rational values enter solely through their zero/half/one tags.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The one fixed row tag used when an intermediate agent values a
source good at its current interpolation level. It depends on `T` and
the intermediate-row index, never on a source-market rational cell. -/
def expandedInterpolationLevelCategory
    (T : ℕ) (t : Fin (2 * T - 1)) : ℕ :=
  expandedEntryCategory (interpolationLevelRat T t)

/-- In the first stage, only source-one goods are raised; in the second,
source-one goods stay at one and source-half goods are raised. -/
def expandedInterpolationCategory
    (T : ℕ) (t : Fin (2 * T - 1)) (sourceTag : ℕ) : ℕ :=
  if t.val < T then
    if sourceTag = 2 then expandedInterpolationLevelCategory T t else 0
  else if sourceTag = 2 then 2
  else if sourceTag = 1 then expandedInterpolationLevelCategory T t
  else 0

theorem expandedInterpolationCategory_le_two
    (T : ℕ) (t : Fin (2 * T - 1)) (sourceTag : ℕ) :
    expandedInterpolationCategory T t sourceTag ≤ 2 := by
  unfold expandedInterpolationCategory expandedInterpolationLevelCategory
  split_ifs <;> first | omega | exact expandedEntryCategory_le_two _

/-- The interpolation rule is completely determined by the three-value
source tag, even at the first-stage endpoint where the level is one. -/
theorem expandedEntryCategory_interpolationValueRat
    (T : ℕ) (t : Fin (2 * T - 1)) (v : ℚ)
    (hv : v = 0 ∨ v = 1 / 2 ∨ v = 1) :
    expandedEntryCategory (interpolationValueRat T t v) =
      expandedInterpolationCategory T t (expandedEntryCategory v) := by
  rcases hv with hzero | hhalf | hone
  · subst v
    by_cases hphase : t.val < T
    · simp [expandedInterpolationCategory,
        expandedInterpolationLevelCategory,
        interpolationValueRat, expandedEntryCategory, hphase]
    · simp [expandedInterpolationCategory,
        expandedInterpolationLevelCategory,
        interpolationValueRat, expandedEntryCategory, hphase]
  · subst v
    by_cases hphase : t.val < T
    · norm_num [expandedInterpolationCategory,
        expandedInterpolationLevelCategory,
        interpolationValueRat, expandedEntryCategory, hphase]
    · norm_num [expandedInterpolationCategory,
        expandedInterpolationLevelCategory,
        interpolationValueRat, expandedEntryCategory, hphase]
  · subst v
    by_cases hphase : t.val < T
    · simp [expandedInterpolationCategory,
        expandedInterpolationLevelCategory,
        interpolationValueRat, expandedEntryCategory, hphase]
    · simp [expandedInterpolationCategory,
        expandedInterpolationLevelCategory,
        interpolationValueRat, expandedEntryCategory, hphase]

/-- Finite population-case category formula using only source cell tags. -/
def expandedNamedCategory
    {n k T d : ℕ}
    (sourceTag : Fin n → Fin n → ℕ)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) : ℕ :=
  match g with
  | .inl (.inl (h, _)) =>
      match a with
      | .inl (.inl (i, _)) => sourceTag i h
      | .inl (.inr _) => 0
      | .inr (i, t) =>
          expandedInterpolationCategory T t (sourceTag i h)
  | .inl (.inr _) => 2
  | .inr _ => 0

theorem expandedNamedCategory_le_two
    {n k T d : ℕ}
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) :
    expandedNamedCategory sourceTag a g ≤ 2 := by
  rcases g with (g | g)
  · rcases g with (g | g)
    · rcases a with (a | a)
      · rcases a with (a | a)
        · simpa [expandedNamedCategory] using htag a.1 g.1
        · simp [expandedNamedCategory]
      · simpa [expandedNamedCategory] using
          expandedInterpolationCategory_le_two T a.2
            (sourceTag a.1 g.1)
    · simp [expandedNamedCategory]
  · simp [expandedNamedCategory]

/-- Exact category of every named expanded cell from the promised
source tags. -/
theorem expandedValueRat_category_eq_named
    {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) :
    expandedEntryCategory (expandedValueRat u a g) =
      expandedNamedCategory
        (fun i h => expandedEntryCategory (u i h)) a g := by
  rcases g with (g | g)
  · rcases g with (g | g)
    · rcases a with (a | a)
      · rcases a with (a | a)
        · rfl
        · simp [expandedValueRat, expandedNamedCategory,
            expandedEntryCategory]
      · simpa [expandedValueRat, expandedNamedCategory] using
          expandedEntryCategory_interpolationValueRat T a.2
            (u a.1 g.1) (hsource a.1 g.1)
    · simp [expandedValueRat, expandedNamedCategory,
        expandedEntryCategory]
  · simp [expandedValueRat, expandedNamedCategory,
      expandedEntryCategory]

/-- The square table's explicit finite coding preserves the exact
source-tag formula. -/
theorem expandedSquareValueRat_category_eq_named
    {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1)
    (i g : Fin (expandedAgentCount n k T)) :
    expandedEntryCategory
        (expandedSquareValueRatExplicit (d := d) u i g) =
      expandedNamedCategory
        (fun a h => expandedEntryCategory (u a h))
        ((expandedAgentCode n k T).symm i)
        ((expandedGoodCode n k T d).symm g) := by
  exact expandedValueRat_category_eq_named u hsource
    ((expandedAgentCode n k T).symm i)
    ((expandedGoodCode n k T d).symm g)

/-- A physical copy repeats the category of its original expanded good.
Its copy label does not enter the source-tag lookup. -/
theorem expandedCopiedEntryCategory_eq_named
    {n k T d Q : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    expandedCopiedEntryCategory (d := d) u i z =
      expandedNamedCategory
        (fun a h => expandedEntryCategory (u a h))
        ((expandedAgentCode n k T).symm i)
        ((expandedGoodCode n k T d).symm
          ((finProdFinEquiv.symm z).1)) := by
  exact expandedSquareValueRat_category_eq_named u hsource i
    ((finProdFinEquiv.symm z).1)

end FairDivision.FE.Hardness
