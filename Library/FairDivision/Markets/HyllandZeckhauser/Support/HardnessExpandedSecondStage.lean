import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedFirstStage

/-!
# The second half of an expanded agent's interpolation path

At path index `t` from `T` through `2T`, high goods stay at one and
middle goods rise from zero to one half. The source's three-value
promise is needed only at the final original-copy endpoint.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The actual second-stage row formula on every copied original good. -/
theorem expandedPath_secondStage_originalGood {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hT : 0 < T) (i h : Fin n) (a c : Fin k)
    (hsource : u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1)
    (t : ℕ) (htlower : T ≤ t) (htupper : t ≤ 2 * T) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t)
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (h, c)))) =
        sourceHighDigit (u i h) +
          ((t - T : ℕ) : ℝ) / ((2 * T : ℕ) : ℝ) *
            sourceMiddleDigit (u i h) := by
  have hTreal : (T : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hT)
  by_cases hstart : t = T
  · subst t
    rw [expandedPath_firstStage_originalGood u hT i h a c T le_rfl]
    have hratio : (T : ℝ) / (T : ℝ) = 1 := div_self hTreal
    simp [hratio]
  · by_cases hend : t = 2 * T
    · subst t
      rw [expandedPath_originalGood_end u hT i h a c]
      have hsub : 2 * T - T = T := by omega
      rw [hsub]
      have hratio : (T : ℝ) / ((2 * T : ℕ) : ℝ) = 1 / 2 := by
        push_cast
        field_simp [hTreal]
      calc
        u i h = sourceHighDigit (u i h) +
            (1 / 2 : ℝ) * sourceMiddleDigit (u i h) :=
          sourceValue_eq_digits (u i h) hsource
        _ = _ := by rw [hratio]
    · have htpos : 0 < t := by omega
      have htend : t < 2 * T := by omega
      rw [expandedPath_originalGood_interior u i h a c t htpos htend]
      let r : Fin (2 * T - 1) := ⟨t - 1, by omega⟩
      have hphase : T ≤ r.val := by dsimp [r]; omega
      change interpolationValue T r (u i h) = _
      rw [interpolationValue_secondDigit T r (u i h) hphase]
      have hlevel : interpolationLevel T r =
          ((t - T : ℕ) : ℝ) / ((2 * T : ℕ) : ℝ) := by
        simp only [interpolationLevel, if_neg (Nat.not_lt.mpr hphase)]
        have hindex : r.val + 1 - T = t - T := by
          dsimp [r]
          omega
        rw [hindex]
        simp only [Nat.cast_mul, Nat.cast_ofNat]
      rw [hlevel]

end FairDivision.FE.Hardness
