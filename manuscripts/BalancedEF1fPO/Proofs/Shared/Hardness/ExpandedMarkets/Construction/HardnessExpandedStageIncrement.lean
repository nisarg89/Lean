import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedStageBundle

/-!
# Actual row increments along both interpolation stages

The bundle formulas show that adjacent path agents differ by a fixed
multiple of high-good mass in the first stage and middle-good mass in
the second. These are the market-specific hypotheses of the generic
adjacent-spending theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An adjacent edge in the first stage adds exactly `1/T` times the
mass of the source agent's high goods. -/
theorem expandedPath_firstStage_increment {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (t : ℕ) (ht : t < T)
    (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedPathAgentNat n k T i a (t + 1)) j =
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedPathAgentNat n k T i a t) j +
      (1 / (T : ℝ)) *
        bundleMass x (expandedOriginalGoodSet n k T d
          (sourceHighSet u i)) j := by
  rw [expandedPath_firstStage_crossValue u x hT i a (t + 1) (by omega) j,
    expandedPath_firstStage_crossValue u x hT i a t (by omega) j]
  have hTreal : (T : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hT)
  push_cast
  field_simp [hTreal]
  ring

/-- An adjacent edge in the second stage adds exactly `1/(2T)` times
the mass of the source agent's middle goods. -/
theorem expandedPath_secondStage_increment {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (t : ℕ) (htlower : T ≤ t) (htupper : t < 2 * T)
    (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedPathAgentNat n k T i a (t + 1)) j =
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedPathAgentNat n k T i a t) j +
      (1 / ((2 * T : ℕ) : ℝ)) *
        bundleMass x (expandedOriginalGoodSet n k T d
          (sourceMiddleSet u i)) j := by
  rw [expandedPath_secondStage_crossValue u x hsource hT i a (t + 1)
      (by omega) (by omega) j,
    expandedPath_secondStage_crossValue u x hsource hT i a t
      htlower (by omega) j]
  have hdenom : ((2 * T : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show 2 * T ≠ 0 by omega)
  have hsucc : t + 1 - T = (t - T) + 1 := by omega
  rw [hsucc]
  push_cast
  field_simp [hdenom]
  ring

end FairDivision.FE.Hardness
