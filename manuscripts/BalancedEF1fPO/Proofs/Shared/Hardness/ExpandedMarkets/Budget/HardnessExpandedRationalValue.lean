import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCoding
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedRationalScales
import Mathlib.Tactic

/-!
# Effective rational valuation table for the expanded FE market

The mathematical market was first described over real values. At the
three-level source promise its entire expanded table is rational and
computable by case analysis on finite agent/good tags. This module
exposes that table without real-equality decisions and proves that its
real cast is exactly the valuation used in the robust recovery proof.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Rational interpolation level for one intermediate agent. -/
def interpolationLevelRat (T : ℕ) (t : Fin (2 * T - 1)) : ℚ :=
  if t.val < T then ((t.val + 1 : ℕ) : ℚ) / (T : ℚ)
  else ((t.val + 1 - T : ℕ) : ℚ) / (2 * (T : ℚ))

/-- Decidable rational form of the paper's two-stage intermediate row. -/
def interpolationValueRat (T : ℕ) (t : Fin (2 * T - 1))
    (v : ℚ) : ℚ :=
  if t.val < T then
    if v = 1 then interpolationLevelRat T t else 0
  else if v = 1 then 1
  else if v = 1 / 2 then interpolationLevelRat T t
  else 0

/-- Named rational population table. -/
def expandedValueRat {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) : ℚ :=
  match g with
  | .inl (.inl (h, _)) =>
      match a with
      | .inl (.inl (i, _)) => u i h
      | .inl (.inr _) => 0
      | .inr (i, t) => interpolationValueRat T t (u i h)
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- Square rational table using the manuscript's explicit finite
agent/good coding. -/
def expandedSquareValueRatExplicit {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) : ℚ :=
  expandedValueRat u
    ((expandedAgentCode n k T).symm i)
    ((expandedGoodCode n k T d).symm g)

/-- Rational and real interpolation levels agree exactly. -/
theorem interpolationLevelRat_cast
    (T : ℕ) (t : Fin (2 * T - 1)) :
    (interpolationLevelRat T t : ℝ) = interpolationLevel T t := by
  by_cases hphase : t.val < T
  · simp only [interpolationLevelRat, interpolationLevel,
      if_pos hphase, Rat.cast_div, Rat.cast_natCast]
  · simp only [interpolationLevelRat, interpolationLevel,
      if_neg hphase, Rat.cast_div, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast]

/-- The rational intermediate row is exactly the real row on the
same rational source entry. -/
theorem interpolationValueRat_cast
    (T : ℕ) (t : Fin (2 * T - 1)) (v : ℚ) :
    (interpolationValueRat T t v : ℝ) =
      interpolationValue T t (v : ℝ) := by
  have hOne : ((v : ℝ) = 1) ↔ v = 1 := by norm_cast
  have hHalf : ((v : ℝ) = 1 / 2) ↔ v = 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_inj (α := ℝ) (p := v) (q := (1 / 2 : ℚ)))
  by_cases hphase : t.val < T
  · by_cases hv : v = 1
    · simp only [interpolationValueRat, interpolationValue,
        if_pos hphase, if_pos hv, if_pos (hOne.mpr hv),
        interpolationLevelRat_cast]
    · simp only [interpolationValueRat, interpolationValue,
        if_pos hphase, if_neg hv, if_neg (hOne.not.mpr hv),
        Rat.cast_zero]
  · by_cases hv : v = 1
    · simp only [interpolationValueRat, interpolationValue,
        if_neg hphase, if_pos hv, if_pos (hOne.mpr hv),
        Rat.cast_one]
    · by_cases hm : v = 1 / 2
      · simp only [interpolationValueRat, interpolationValue,
          if_neg hphase, if_neg hv, if_neg (hOne.not.mpr hv),
          if_pos hm, if_pos (hHalf.mpr hm),
          interpolationLevelRat_cast]
      · simp only [interpolationValueRat, interpolationValue,
          if_neg hphase, if_neg hv, if_neg (hOne.not.mpr hv),
          if_neg hm, if_neg (hHalf.not.mpr hm), Rat.cast_zero]

/-- Pointwise equality of the rational named market and the real
market in the recovery proof. -/
theorem expandedValueRat_cast
    {n k T d : ℕ} (u : Fin n → Fin n → ℚ)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) :
    (expandedValueRat u a g : ℝ) =
      expandedValue (fun i h => (u i h : ℝ)) a g := by
  rcases g with (g | g)
  · rcases g with (g | g)
    · rcases a with (a | a)
      · rcases a with (a | a)
        · rfl
        · simp only [expandedValueRat, expandedValue, Rat.cast_zero]
      · simpa only [expandedValueRat, expandedValue] using
          interpolationValueRat_cast T a.2 (u a.1 g.1)
    · simp only [expandedValueRat, expandedValue, Rat.cast_one]
  · simp only [expandedValueRat, expandedValue, Rat.cast_zero]

/-- The real cast of the computable square rational table is exactly
`expandedSquareValueExplicit`, with no reindexing choice. -/
theorem expandedSquareValueRatExplicit_cast
    {n k T d : ℕ} (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) :
    (expandedSquareValueRatExplicit (d := d) u i g : ℝ) =
      expandedSquareValueExplicit (d := d)
        (fun a b => (u a b : ℝ)) i g := by
  exact expandedValueRat_cast u
    ((expandedAgentCode n k T).symm i)
    ((expandedGoodCode n k T d).symm g)

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- The rational expanded market has exactly the paper's rowwise
three-level promise, before square reindexing. -/
theorem expandedValueRat_threeLevels
    {n k T d : ℕ} (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (a : ExpandedAgent n k T) :
    ∃ r : ℚ, ∀ g : ExpandedGood n k T d,
      expandedValueRat u a g = 0 ∨
      expandedValueRat u a g = r ∨
      expandedValueRat u a g = 1 := by
  rcases a with (a | a)
  · rcases a with (a | a)
    · rcases a with ⟨i, _⟩
      refine ⟨1 / 2, ?_⟩
      intro g
      rcases g with (g | g)
      · rcases g with (g | g)
        · simpa [expandedValueRat] using hsource i g.1
        · simp [expandedValueRat]
      · simp [expandedValueRat]
    · refine ⟨0, ?_⟩
      intro g
      rcases g with (g | g)
      · rcases g with (g | g) <;> simp [expandedValueRat]
      · simp [expandedValueRat]
  · rcases a with ⟨i, t⟩
    refine ⟨interpolationLevelRat T t, ?_⟩
    intro g
    rcases g with (g | g)
    · rcases g with (g | g)
      · by_cases hphase : t.val < T
        · by_cases hv : u i g.1 = 1
          · exact Or.inr (Or.inl (by
              simp only [expandedValueRat, interpolationValueRat,
                if_pos hphase, if_pos hv]))
          · exact Or.inl (by
              simp only [expandedValueRat, interpolationValueRat,
                if_pos hphase, if_neg hv])
        · by_cases hv : u i g.1 = 1
          · exact Or.inr (Or.inr (by
              simp only [expandedValueRat, interpolationValueRat,
                if_neg hphase, if_pos hv]))
          · by_cases hm : u i g.1 = 1 / 2
            · exact Or.inr (Or.inl (by
                simp only [expandedValueRat, interpolationValueRat,
                  if_neg hphase, if_neg hv, if_pos hm]))
            · exact Or.inl (by
                simp only [expandedValueRat, interpolationValueRat,
                  if_neg hphase, if_neg hv, if_neg hm])
      · simp [expandedValueRat]
    · simp [expandedValueRat]

/-- The square rational table satisfies the same three-level promise. -/
theorem expandedSquareValueRatExplicit_threeLevels
    {n k T d : ℕ} (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i : Fin (expandedAgentCount n k T)) :
    ∃ r : ℚ, ∀ g : Fin (expandedAgentCount n k T),
      expandedSquareValueRatExplicit (d := d) u i g = 0 ∨
      expandedSquareValueRatExplicit (d := d) u i g = r ∨
      expandedSquareValueRatExplicit (d := d) u i g = 1 := by
  obtain ⟨r, hr⟩ := expandedValueRat_threeLevels
    (d := d) u hsource ((expandedAgentCode n k T).symm i)
  exact ⟨r, fun g =>
    hr ((expandedGoodCode n k T d).symm g)⟩

end FairDivision.FE.Hardness
