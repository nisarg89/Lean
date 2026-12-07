import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedBounds

/-!
# Interpolation agents are dominated by their original endpoints

The robust-hardness proof uses this pointwise inequality to transfer
the utility gap from every original copy to its interpolation agents
with one extra envy error.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- During the second stage, the middle-good level has reached at most
its source endpoint value of one half. -/
theorem interpolationLevel_le_half_second (T : ℕ)
    (t : Fin (2 * T - 1)) (hphase : ¬ t.val < T) :
    interpolationLevel T t ≤ 1 / 2 := by
  have hT : 0 < T := by
    have ht := t.isLt
    omega
  have hn : t.val + 1 - T ≤ T := by
    have ht := t.isLt
    omega
  have hr : ((t.val + 1 - T : ℕ) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * T := by positivity
  simp only [interpolationLevel, if_neg hphase]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- Each intermediate original-good value is at most its final source
value when the source has levels `0`, `1/2`, and `1`. -/
theorem interpolationValue_le_source (T : ℕ)
    (t : Fin (2 * T - 1)) (v : ℝ)
    (hv : v = 0 ∨ v = 1 / 2 ∨ v = 1) :
    interpolationValue T t v ≤ v := by
  rcases hv with h0 | hmid | hhigh
  · subst v
    by_cases hphase : t.val < T <;>
      simp [interpolationValue, hphase]
  · subst v
    by_cases hphase : t.val < T
    · simp [interpolationValue, hphase]
    · have hlevel := interpolationLevel_le_half_second T t hphase
      simpa [interpolationValue, hphase] using hlevel
  · subst v
    by_cases hphase : t.val < T
    · have hlevel := interpolationLevel_le_one T t
      simpa [interpolationValue, hphase] using hlevel
    · simp [interpolationValue, hphase]

/-- On the whole expanded good set, an interpolation agent's valuation
is coordinatewise dominated by every original copy of her endpoint. -/
theorem expandedValue_interpolation_le_original {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i : Fin n) (t : Fin (2 * T - 1)) (c : Fin k)
    (g : ExpandedGood n k T d) :
    expandedValue u (Sum.inr (i, t)) g ≤
      expandedValue u (Sum.inl (Sum.inl (i, c))) g := by
  rcases g with (g | g)
  · rcases g with (g | g)
    · exact interpolationValue_le_source T t (u i g.1) (hsource i g.1)
    · simp [expandedValue]
  · simp [expandedValue]

end FairDivision.FE.Hardness
