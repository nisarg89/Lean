import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedPathValues
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessInterpolationDigits

/-!
# The first half of an expanded agent's interpolation path

At path index `t ≤ T`, an original good has its source high-good
indicator multiplied by `t/T`. This is the concrete fixed-vector
formula used in the first spending stage of the manuscript.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- On the first stage, every original-good value changes linearly
from zero to its high-good indicator in `T` equal steps. -/
theorem expandedPath_firstStage_originalGood {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hT : 0 < T) (i h : Fin n) (a c : Fin k)
    (t : ℕ) (ht : t ≤ T) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t)
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (h, c)))) =
        ((t : ℕ) : ℝ) / (T : ℝ) * sourceHighDigit (u i h) := by
  by_cases ht0 : t = 0
  · subst t
    rw [expandedPath_originalGood_zero]
    simp
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have htend : t < 2 * T := by omega
    rw [expandedPath_originalGood_interior u i h a c t htpos htend]
    let r : Fin (2 * T - 1) := ⟨t - 1, by omega⟩
    have hphase : r.val < T := by dsimp [r]; omega
    change interpolationValue T r (u i h) = _
    rw [interpolationValue_firstDigit T r (u i h) hphase]
    have hlevel : interpolationLevel T r = (t : ℝ) / (T : ℝ) := by
      simp only [interpolationLevel, if_pos hphase]
      have hsucc : r.val + 1 = t := by
        dsimp [r]
        omega
      rw [hsucc]
    rw [hlevel]

end FairDivision.FE.Hardness
