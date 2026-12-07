import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedMarket

/-!
# Unit bounds for the expanded robustness market

The common-improvement dual is proved for utilities in `[0,1]`.
These lemmas check that the manuscript's two-stage interpolation and
added goods preserve those bounds.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every intermediate level is nonnegative. -/
theorem interpolationLevel_nonneg (T : ℕ)
    (t : Fin (2 * T - 1)) :
    0 ≤ interpolationLevel T t := by
  unfold interpolationLevel
  split_ifs <;> positivity

/-- Every intermediate level is at most one. -/
theorem interpolationLevel_le_one (T : ℕ)
    (t : Fin (2 * T - 1)) :
    interpolationLevel T t ≤ 1 := by
  have hT : 0 < T := by
    have ht := t.isLt
    omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  unfold interpolationLevel
  split_ifs with hphase
  · have hn : t.val + 1 ≤ T := by omega
    have hr : ((t.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast hn
    apply (div_le_iff₀ hTr).2
    nlinarith
  · have ht := t.isLt
    have hn : t.val + 1 - T ≤ 2 * T := by omega
    have hr : ((t.val + 1 - T : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
      exact_mod_cast hn
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * T)).2
    nlinarith

/-- Intermediate original-good values stay in `[0,1]`. -/
theorem interpolationValue_unitBounds (T : ℕ)
    (t : Fin (2 * T - 1)) (v : ℝ) :
    0 ≤ interpolationValue T t v ∧ interpolationValue T t v ≤ 1 := by
  have hlow := interpolationLevel_nonneg T t
  have hhigh := interpolationLevel_le_one T t
  rcases interpolationValue_threeLevels T t v with h | h | h
  · rw [h]
    constructor <;> norm_num
  · rw [h]
    exact ⟨hlow, hhigh⟩
  · rw [h]
    constructor <;> norm_num

/-- Every valuation in the expanded market lies in `[0,1]`. -/
theorem expandedValue_unitBounds {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (a : ExpandedAgent n k T) (g : ExpandedGood n k T d) :
    0 ≤ expandedValue u a g ∧ expandedValue u a g ≤ 1 := by
  rcases g with (g | g)
  · rcases g with (g | g)
    · rcases a with (a | a)
      · rcases a with (a | a)
        · rcases hsource a.1 g.1 with h | h | h <;>
            simp [expandedValue, h] <;> norm_num
        · simp [expandedValue]
      · exact interpolationValue_unitBounds T a.2 (u a.1 g.1)
    · simp [expandedValue]
  · simp [expandedValue]

/-- The same unit bounds on the square-table presentation used by the
existing LP theorem. -/
theorem expandedSquareValue_unitBounds {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i g : Fin (expandedAgentCount n k T)) :
    0 ≤ expandedSquareValue (d := d) u i g ∧
      expandedSquareValue (d := d) u i g ≤ 1 := by
  exact expandedValue_unitBounds u hsource _ _

end FairDivision.FE.Hardness
